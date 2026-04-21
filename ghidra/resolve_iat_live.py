"""
IAT Live Resolver: Capture resolved API addresses from a running process.

Themida zeroes the IAT in static PE files -- APIs are only resolved at runtime.
This script attaches to the live process, reads the pointer-table entries from
the target module's memory, and resolves them against loaded DLL exports.

Output: fixup.tsv consumed by IATReconstructor.java (--mode fixup).

Usage:
  # Step 1: Find the process (e.g., I3GProc.exe hosting I3GManager.dll)
  tasklist | findstr I3GProc

  # Step 2: Capture IAT
  python resolve_iat_live.py --pid 1234 --module I3GManager.dll --ghidra-base 0x10000000 -o iat_fixup.tsv

  # Step 3: In Ghidra, run IATReconstructor.java and select iat_fixup.tsv

Options:
  --pid            Target process PID
  --module         Name of the DLL to resolve (e.g., I3GManager.dll)
  --ghidra-base    Base address used in the Ghidra project (default: auto from PE preferred base)
  --scan-range     RVA range to scan for pointers (default: scan .rdata + .data sections)
  --all-pointers   Scan ALL 4-byte-aligned addresses in data sections (slow but thorough)
  -o / --output    Output file (default: iat_fixup.tsv)
"""

import argparse
import ctypes
import ctypes.wintypes as wt
import os
import struct
import sys
from pathlib import Path

try:
    import pefile
except ImportError:
    print("ERROR: pefile required.  pip install pefile", file=sys.stderr)
    sys.exit(1)


# ------------------------------------------------------------------ #
#  Win32 API wrappers
# ------------------------------------------------------------------ #

kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
psapi = ctypes.WinDLL("psapi", use_last_error=True)

PROCESS_QUERY_INFORMATION = 0x0400
PROCESS_VM_READ = 0x0010


TH32CS_SNAPMODULE = 0x00000008
TH32CS_SNAPMODULE32 = 0x00000010


class MODULEENTRY32W(ctypes.Structure):
    _fields_ = [
        ("dwSize", wt.DWORD),
        ("th32ModuleID", wt.DWORD),
        ("th32ProcessID", wt.DWORD),
        ("GlblcntUsage", wt.DWORD),
        ("ProccntUsage", wt.DWORD),
        ("modBaseAddr", ctypes.c_ulonglong),  # use c_ulonglong to avoid overflow
        ("modBaseSize", wt.DWORD),
        ("hModule", ctypes.c_ulonglong),
        ("szModule", ctypes.c_wchar * 256),
        ("szExePath", ctypes.c_wchar * 260),
    ]


def open_process(pid):
    h = kernel32.OpenProcess(
        PROCESS_QUERY_INFORMATION | PROCESS_VM_READ, False, pid)
    if not h:
        raise RuntimeError(
            f"OpenProcess({pid}) failed (error {ctypes.get_last_error()}). "
            f"Run as Administrator if needed.")
    return h


def enum_modules(pid):
    """Return [(name, base, size, full_path), ...] via Toolhelp32 snapshot."""
    hSnap = kernel32.CreateToolhelp32Snapshot(
        TH32CS_SNAPMODULE | TH32CS_SNAPMODULE32, pid)
    if hSnap == -1 or hSnap == 0xFFFFFFFF or hSnap == ctypes.c_void_p(-1).value:
        raise RuntimeError(
            f"CreateToolhelp32Snapshot failed (error {ctypes.get_last_error()}). "
            f"Run as Administrator if needed.")

    result = []
    me = MODULEENTRY32W()
    me.dwSize = ctypes.sizeof(MODULEENTRY32W)

    try:
        if not kernel32.Module32FirstW(hSnap, ctypes.byref(me)):
            return result

        while True:
            name = me.szModule.lower()
            base = me.modBaseAddr
            size = me.modBaseSize
            path = me.szExePath
            result.append((name, base, size, path))
            me.dwSize = ctypes.sizeof(MODULEENTRY32W)
            if not kernel32.Module32NextW(hSnap, ctypes.byref(me)):
                break
    finally:
        kernel32.CloseHandle(hSnap)

    return result


def read_mem(hProc, addr, size):
    buf = ctypes.create_string_buffer(size)
    nread = ctypes.c_size_t()
    ok = kernel32.ReadProcessMemory(
        hProc, ctypes.c_void_p(addr), buf, size, ctypes.byref(nread))
    if not ok:
        return None
    return buf.raw[:nread.value]


def read_dword(hProc, addr):
    data = read_mem(hProc, addr, 4)
    if data is None or len(data) < 4:
        return None
    return struct.unpack("<I", data)[0]


# ------------------------------------------------------------------ #
#  Export table extraction
# ------------------------------------------------------------------ #

SYSROOT = Path(os.environ.get("SYSTEMROOT", r"C:\Windows"))


def find_dll_on_disk(name, full_path=None):
    if full_path and os.path.isfile(full_path):
        return Path(full_path)
    for d in [SYSROOT / "SysWOW64", SYSROOT / "System32"]:
        p = d / name
        if p.exists():
            return p
    return None


def build_api_map(modules):
    """Build { runtime_addr -> (api_name, module_name) }."""
    api_map = {}
    for name, base, size, full_path in modules:
        dll_path = find_dll_on_disk(name, full_path)
        if dll_path is None:
            continue
        try:
            pe = pefile.PE(str(dll_path), fast_load=True)
            pe.parse_data_directories(
                directories=[pefile.DIRECTORY_ENTRY["IMAGE_DIRECTORY_ENTRY_EXPORT"]])
            if hasattr(pe, "DIRECTORY_ENTRY_EXPORT"):
                for exp in pe.DIRECTORY_ENTRY_EXPORT.symbols:
                    if exp.name and exp.address:
                        addr = base + exp.address
                        api_map[addr] = (
                            exp.name.decode("utf-8", errors="replace"), name)
            pe.close()
        except Exception:
            pass
    return api_map


# ------------------------------------------------------------------ #
#  Section scanning
# ------------------------------------------------------------------ #

def get_data_sections(dll_path):
    """Return list of (rva, size, name) for data sections (.rdata, .data, etc)."""
    pe = pefile.PE(str(dll_path), fast_load=True)
    sections = []
    for sec in pe.sections:
        sname = sec.Name.rstrip(b"\x00").decode("utf-8", errors="replace")
        # Include sections likely to contain IAT / pointer tables
        if any(k in sname.lower() for k in [".rdata", ".data", ".idata", ".didat"]):
            sections.append((sec.VirtualAddress, sec.Misc_VirtualSize, sname))
    # If Themida, also include unnamed/packed sections
    for sec in pe.sections:
        sname = sec.Name.rstrip(b"\x00").decode("utf-8", errors="replace")
        if sname not in [s[2] for s in sections]:
            chars = sec.Characteristics
            # Readable, initialized data, not code
            if (chars & 0x40000000) and (chars & 0x00000040) and not (chars & 0x20000000):
                sections.append((sec.VirtualAddress, sec.Misc_VirtualSize, sname))
    pe.close()
    return sections


# ------------------------------------------------------------------ #
#  Main pipeline
# ------------------------------------------------------------------ #

def main():
    ap = argparse.ArgumentParser(
        description="Capture resolved IAT from live Themida process")
    ap.add_argument("--pid", type=int, required=True, help="Target process PID")
    ap.add_argument("--module", required=True,
                    help="Module name to resolve (e.g., I3GManager.dll)")
    ap.add_argument("--ghidra-base", type=lambda x: int(x, 16), default=None,
                    help="Base address in Ghidra project (hex, e.g., 0x10000000)")
    ap.add_argument("--scan-rva",
                    help="Explicit RVA range to scan: start-end (hex)")
    ap.add_argument("--all-sections", action="store_true",
                    help="Scan all data sections (not just .rdata/.data)")
    ap.add_argument("-o", "--output", default="iat_fixup.tsv")
    args = ap.parse_args()

    mod_lower = args.module.lower()

    # ---- Open process ----
    print(f"[1/5] Opening process PID {args.pid} ...")
    hProc = open_process(args.pid)

    # ---- Enumerate modules ----
    print(f"[2/5] Enumerating modules ...")
    modules = enum_modules(args.pid)
    print(f"       {len(modules)} modules loaded")

    # Find target module
    target = None
    for m in modules:
        if m[0] == mod_lower:
            target = m
            break
    if target is None:
        print(f"  ERROR: Module '{args.module}' not found in process.")
        print(f"  Available modules:")
        for m in modules[:30]:
            print(f"    {m[0]:30s}  base=0x{m[1]:08x}  size=0x{m[2]:06x}")
        return

    mod_name, mod_base, mod_size, mod_path = target
    print(f"       Target: {mod_name}  base=0x{mod_base:08x}  size=0x{mod_size:x}")

    # Ghidra base address
    ghidra_base = args.ghidra_base
    if ghidra_base is None:
        # Try to read preferred base from PE header
        dll_path = find_dll_on_disk(mod_name, mod_path)
        if dll_path:
            pe = pefile.PE(str(dll_path), fast_load=True)
            ghidra_base = pe.OPTIONAL_HEADER.ImageBase
            pe.close()
        else:
            ghidra_base = mod_base
    print(f"       Ghidra base: 0x{ghidra_base:08x}  (offset = 0x{mod_base - ghidra_base:+x})")

    # ---- Build API map ----
    print(f"[3/5] Building API map from {len(modules)} modules ...")
    api_map = build_api_map(modules)
    print(f"       {len(api_map)} API addresses indexed")

    # ---- Determine scan regions ----
    print(f"[4/5] Scanning pointer tables ...")

    scan_regions = []  # (rva, size, name)

    if args.scan_rva:
        parts = args.scan_rva.split("-")
        rva_start = int(parts[0], 16)
        rva_end = int(parts[1], 16) if len(parts) > 1 else rva_start + 0x10000
        scan_regions.append((rva_start, rva_end - rva_start, "manual"))
    else:
        # Auto-detect from PE sections
        dll_path = find_dll_on_disk(mod_name, mod_path)
        if dll_path:
            sections = get_data_sections(dll_path)
            for rva, size, sname in sections:
                scan_regions.append((rva, size, sname))

    if not scan_regions:
        # Fallback: scan entire module data region
        scan_regions.append((0, mod_size, "full_module"))

    total_scan = sum(r[1] for r in scan_regions)
    print(f"       Regions: {len(scan_regions)}, total {total_scan // 1024} KB")
    for rva, size, sname in scan_regions:
        print(f"         {sname:12s}  RVA 0x{rva:06x}  size 0x{size:x}")

    # ---- Scan and resolve ----
    fixups = []       # (ghidra_addr, api_name, module_name)
    scanned = 0
    null_count = 0
    self_ref_count = 0
    resolved = 0
    unresolved_ranges = {}  # bucket -> count

    for rva, size, sname in scan_regions:
        live_start = mod_base + rva
        # Read the entire section at once (faster than per-pointer)
        section_data = read_mem(hProc, live_start, size)
        if section_data is None:
            print(f"       SKIP {sname}: memory read failed at 0x{live_start:08x}")
            continue

        # Scan for 4-byte aligned pointer-sized values
        for offset in range(0, len(section_data) - 3, 4):
            val = struct.unpack_from("<I", section_data, offset)[0]
            scanned += 1

            if val == 0:
                null_count += 1
                continue

            # Self-reference (within module)?
            if mod_base <= val < mod_base + mod_size:
                self_ref_count += 1
                continue

            # Skip obvious non-pointer values
            if val < 0x10000 or val >= 0x80000000:
                continue

            # Look up in API map
            info = api_map.get(val)
            if info:
                api_name, from_module = info
                ghidra_addr = ghidra_base + rva + offset
                fixups.append((ghidra_addr, api_name, from_module))
                resolved += 1
            else:
                # Record for range analysis
                bucket = val & 0xFFFF0000
                unresolved_ranges[bucket] = unresolved_ranges.get(bucket, 0) + 1

    print(f"       Scanned {scanned} dwords: {null_count} null, "
          f"{self_ref_count} self-ref, {resolved} resolved")

    # ---- Write fixup file ----
    print(f"[5/5] Writing {len(fixups)} fixups -> {args.output}")

    # Deduplicate (same ghidra address may be scanned multiple times)
    seen = set()
    unique_fixups = []
    for f in fixups:
        if f[0] not in seen:
            seen.add(f[0])
            unique_fixups.append(f)

    mod_stats = {}
    with open(args.output, "w", encoding="utf-8") as f:
        f.write("# IAT Live Fixup -- generated by resolve_iat_live.py\n")
        f.write(f"# Process: PID {args.pid}, Module: {args.module}\n")
        f.write(f"# Ghidra base: 0x{ghidra_base:08x}, Live base: 0x{mod_base:08x}\n")
        f.write("# FORMAT: ghidra_addr\\tnew_label\\tapi_name\\tmodule\n")
        for ghidra_addr, api_name, from_module in sorted(unique_fixups):
            mod_short = from_module.rsplit(".", 1)[0] if "." in from_module else from_module
            label = f"IAT_{mod_short}_{sanitize(api_name)}"
            f.write(f"0x{ghidra_addr:08x}\t{label}\t{api_name}\t{from_module}\n")
            mod_stats[from_module] = mod_stats.get(from_module, 0) + 1

    print(f"\n  Results:")
    print(f"    Unique fixups: {len(unique_fixups)}")
    if mod_stats:
        print(f"    Per-module:")
        for mod, cnt in sorted(mod_stats.items(), key=lambda x: -x[1]):
            print(f"      {mod:30s} {cnt:4d}")

    # Report unresolved ranges
    if unresolved_ranges:
        print(f"\n    Unresolved pointer ranges (may need additional modules):")
        for bucket in sorted(unresolved_ranges, key=lambda b: -unresolved_ranges[b])[:10]:
            cnt = unresolved_ranges[bucket]
            if cnt >= 3:
                print(f"      0x{bucket:08x}xxxx  {cnt} pointers")

    print(f"\n  Next steps:")
    print(f"    1. Open Ghidra project")
    print(f"    2. Run IATReconstructor.java")
    print(f"    3. Select: {args.output}")
    print(f"    4. Run ObservableQuotient.java (Ctrl+Shift+Q)")

    kernel32.CloseHandle(hProc)


def sanitize(s):
    return "".join(c if c.isalnum() or c == "_" else "_" for c in s)


if __name__ == "__main__":
    main()
