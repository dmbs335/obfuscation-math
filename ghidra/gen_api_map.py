"""
IAT Reconstruction Helper: Generate API Address Map from System DLLs

Reads loaded module base addresses, parses each DLL's export table,
and writes a TSV mapping: rebased_address -> api_name -> module.

Usage:
  # From running process (simplest -- just need PID):
  python gen_api_map.py --pid 1234 -o api_map.tsv

  # From module list file (name + base addr):
  python gen_api_map.py --modules modules.txt -o api_map.tsv

  # From x64dbg Modules tab copy-paste:
  python gen_api_map.py --x64dbg x64dbg_modules.txt -o api_map.tsv

modules.txt format (whitespace-separated):
  kernel32.dll 0x75000000
  ntdll.dll    0x77000000
  msvcrt.dll   0x76100000
"""

import argparse
import os
import struct
import sys
from pathlib import Path

try:
    import pefile
except ImportError:
    print("ERROR: pefile required.  pip install pefile", file=sys.stderr)
    sys.exit(1)


SYSROOT = Path(os.environ.get("SYSTEMROOT", r"C:\Windows"))
SYSTEM32 = SYSROOT / "System32"
SYSWOW64 = SYSROOT / "SysWOW64"


# ------------------------------------------------------------------ #
#  DLL location
# ------------------------------------------------------------------ #

def find_dll(name, prefer_32bit=True):
    name_lower = name.lower()
    dirs = [SYSWOW64, SYSTEM32] if prefer_32bit else [SYSTEM32, SYSWOW64]
    for d in dirs:
        p = d / name_lower
        if p.exists():
            return p
    for p_str in os.environ.get("PATH", "").split(";"):
        p = Path(p_str) / name_lower
        if p.exists():
            return p
    return None


# ------------------------------------------------------------------ #
#  Module list parsers
# ------------------------------------------------------------------ #

def parse_module_list(path):
    """name base_hex [size_hex]  -- one per line."""
    modules = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            if len(parts) >= 2:
                name = parts[0]
                base = int(parts[1], 16)
                modules.append((name, base, None))
    return modules


def parse_x64dbg_modules(path):
    """
    x64dbg Modules tab -> copy/paste.  Supports:
      Name  Base  Size  Entry  Path          (header row auto-skipped)
    Both tab-separated and space-separated.
    """
    modules = []
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            # skip header
            low = line.lower()
            if low.startswith("name") or low.startswith("module"):
                continue
            # try tab first, then whitespace
            parts = line.split("\t") if "\t" in line else line.split()
            if len(parts) < 2:
                continue
            name = parts[0].strip()
            base_str = parts[1].strip().replace("`", "")
            try:
                base = int(base_str, 16)
            except ValueError:
                continue
            # optional: full path in last column
            full_path = parts[-1].strip() if len(parts) >= 5 else None
            if full_path and not os.path.isfile(full_path):
                full_path = None
            modules.append((name, base, full_path))
    return modules


def from_pid(pid):
    """Enumerate modules of a live process via Win32 API."""
    import ctypes
    from ctypes import wintypes

    PROCESS_QUERY_INFORMATION = 0x0400
    PROCESS_VM_READ = 0x0010

    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    psapi = ctypes.WinDLL("psapi", use_last_error=True)

    hProcess = kernel32.OpenProcess(
        PROCESS_QUERY_INFORMATION | PROCESS_VM_READ, False, pid)
    if not hProcess:
        raise RuntimeError(
            f"OpenProcess({pid}) failed: error {ctypes.get_last_error()}")

    try:
        hMods = (ctypes.c_void_p * 1024)()
        cbNeeded = wintypes.DWORD()

        # LIST_MODULES_ALL = 0x03  (32+64 bit modules)
        ok = psapi.EnumProcessModulesEx(
            hProcess, hMods, ctypes.sizeof(hMods),
            ctypes.byref(cbNeeded), 0x03)
        if not ok:
            raise RuntimeError(
                f"EnumProcessModulesEx failed: error {ctypes.get_last_error()}")

        n = cbNeeded.value // ctypes.sizeof(ctypes.c_void_p)
        modules = []
        modpath = ctypes.create_unicode_buffer(512)

        # MODULEINFO: lpBaseOfDll(ptr), SizeOfImage(DWORD), EntryPoint(ptr)
        class MODULEINFO(ctypes.Structure):
            _fields_ = [
                ("lpBaseOfDll", ctypes.c_void_p),
                ("SizeOfImage", wintypes.DWORD),
                ("EntryPoint", ctypes.c_void_p),
            ]

        for i in range(n):
            hMod = hMods[i]
            psapi.GetModuleFileNameExW(hProcess, hMod, modpath, 512)
            mi = MODULEINFO()
            psapi.GetModuleInformation(
                hProcess, hMod, ctypes.byref(mi), ctypes.sizeof(mi))
            base = mi.lpBaseOfDll if mi.lpBaseOfDll else 0
            full = modpath.value
            name = os.path.basename(full)
            modules.append((name, base, full))

        return modules
    finally:
        kernel32.CloseHandle(hProcess)


# ------------------------------------------------------------------ #
#  Export extraction
# ------------------------------------------------------------------ #

def extract_exports(dll_path, base_addr):
    """Parse PE export table; return {rebased_addr: api_name}."""
    pe = pefile.PE(str(dll_path), fast_load=True)
    pe.parse_data_directories(
        directories=[pefile.DIRECTORY_ENTRY["IMAGE_DIRECTORY_ENTRY_EXPORT"]])

    exports = {}
    if hasattr(pe, "DIRECTORY_ENTRY_EXPORT"):
        for exp in pe.DIRECTORY_ENTRY_EXPORT.symbols:
            if exp.name and exp.address:
                addr = base_addr + exp.address
                exports[addr] = exp.name.decode("utf-8", errors="replace")
    pe.close()
    return exports


# ------------------------------------------------------------------ #
#  Main
# ------------------------------------------------------------------ #

def main():
    ap = argparse.ArgumentParser(
        description="Generate API address map for Ghidra IAT reconstruction")

    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--pid", type=int,
                     help="PID of running process (auto-detect modules)")
    grp.add_argument("--modules",
                     help="Module list file  (name base_hex)")
    grp.add_argument("--x64dbg",
                     help="x64dbg Modules tab export")

    ap.add_argument("-o", "--output", default="api_map.tsv",
                    help="Output TSV file  (default: api_map.tsv)")
    ap.add_argument("--32bit", dest="prefer32", action="store_true",
                    default=True, help="Prefer SysWOW64 DLLs (default)")
    ap.add_argument("--64bit", dest="prefer32", action="store_false",
                    help="Prefer System32 DLLs")
    ap.add_argument("--dll-dir",
                    help="Extra DLL search directory")
    ap.add_argument("--skip-self", action="store_true",
                    help="Skip the main EXE module (first entry)")

    args = ap.parse_args()

    # -- collect modules --
    if args.pid:
        modules = from_pid(args.pid)
        print(f"Process PID {args.pid}: {len(modules)} modules")
    elif args.modules:
        modules = parse_module_list(args.modules)
    else:
        modules = parse_x64dbg_modules(args.x64dbg)

    if args.skip_self and modules:
        skipped = modules[0]
        modules = modules[1:]
        print(f"  Skipped main module: {skipped[0]}")

    print(f"  Processing {len(modules)} modules ...")

    # -- extract exports --
    all_exports = {}       # addr -> (api_name, module_name)
    total = 0

    for name, base, full_path in modules:
        dll_path = None
        if full_path and os.path.isfile(full_path):
            dll_path = Path(full_path)
        elif args.dll_dir:
            cand = Path(args.dll_dir) / name
            if cand.exists():
                dll_path = cand
        if dll_path is None:
            dll_path = find_dll(name, args.prefer32)

        if dll_path is None or not dll_path.exists():
            print(f"    SKIP  {name}  (not found on disk)")
            continue

        try:
            exports = extract_exports(dll_path, base)
            for addr, api_name in exports.items():
                all_exports[addr] = (api_name, name)
            total += len(exports)
            print(f"    OK    {name:30s}  base=0x{base:08x}  exports={len(exports):5d}  ({dll_path})")
        except Exception as e:
            print(f"    ERR   {name}: {e}")

    # -- write output --
    with open(args.output, "w", encoding="utf-8") as f:
        f.write("# IAT Reconstruction API Map\n")
        f.write("# address\tapi_name\tmodule\n")
        f.write(f"# {len(modules)} modules, {total} exports\n")
        for addr in sorted(all_exports):
            api_name, mod_name = all_exports[addr]
            f.write(f"0x{addr:08x}\t{api_name}\t{mod_name}\n")

    print(f"\n  Wrote {total} entries -> {args.output}")
    print(f"  Next: open Ghidra -> run IATReconstructor.java -> select {args.output}")


if __name__ == "__main__":
    main()
