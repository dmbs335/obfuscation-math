"""
Read specific DAT_ pointer values from live process to diagnose Themida IAT.
"""
import ctypes
import ctypes.wintypes as wt
import struct
import sys

kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)

PROCESS_QUERY_INFORMATION = 0x0400
PROCESS_VM_READ = 0x0010


def read_dword(hProc, addr):
    buf = ctypes.create_string_buffer(4)
    n = ctypes.c_size_t()
    ok = kernel32.ReadProcessMemory(hProc, ctypes.c_void_p(addr), buf, 4, ctypes.byref(n))
    if not ok:
        return None
    return struct.unpack("<I", buf.raw[:4])[0]


def main():
    pid = int(sys.argv[1])
    ghidra_base = 0x10000000
    live_base = int(sys.argv[2], 16) if len(sys.argv) > 2 else None

    hProc = kernel32.OpenProcess(PROCESS_QUERY_INFORMATION | PROCESS_VM_READ, False, pid)
    if not hProc:
        print(f"Cannot open PID {pid}")
        return

    if live_base is None:
        # Get I3GManager.dll base from Toolhelp32
        TH32CS_SNAPMODULE = 0x08
        TH32CS_SNAPMODULE32 = 0x10

        class ME(ctypes.Structure):
            _fields_ = [
                ("dwSize", wt.DWORD), ("th32ModuleID", wt.DWORD),
                ("th32ProcessID", wt.DWORD), ("GlblcntUsage", wt.DWORD),
                ("ProccntUsage", wt.DWORD), ("modBaseAddr", ctypes.c_ulonglong),
                ("modBaseSize", wt.DWORD), ("hModule", ctypes.c_ulonglong),
                ("szModule", ctypes.c_wchar * 256), ("szExePath", ctypes.c_wchar * 260),
            ]

        hSnap = kernel32.CreateToolhelp32Snapshot(TH32CS_SNAPMODULE | TH32CS_SNAPMODULE32, pid)
        me = ME()
        me.dwSize = ctypes.sizeof(ME)
        if kernel32.Module32FirstW(hSnap, ctypes.byref(me)):
            while True:
                if "i3gmanager" in me.szModule.lower():
                    live_base = me.modBaseAddr
                    break
                me.dwSize = ctypes.sizeof(ME)
                if not kernel32.Module32NextW(hSnap, ctypes.byref(me)):
                    break
        kernel32.CloseHandle(hSnap)

    if live_base is None:
        print("Could not find I3GManager.dll in process")
        return

    offset = live_base - ghidra_base
    print(f"PID: {pid}")
    print(f"Ghidra base: 0x{ghidra_base:08x}")
    print(f"Live base:   0x{live_base:08x}")
    print(f"Offset:      0x{offset:08x}")
    print()

    # DAT_ addresses from DumpPointerRanges (first 30 zeroed entries in static file)
    dat_addrs = [
        0x1005c67c, 0x1005c708, 0x1005c70c, 0x1005c724,
        0x1005c728, 0x1005c734, 0x1005c738, 0x1005c73c,
        0x1005cd20, 0x1005d07a, 0x1005de54, 0x1005dea0,
        0x1005f038, 0x1005ff24, 0x10061a54, 0x10061a74,
        0x10061a84, 0x10061aac, 0x10061ac8, 0x10061ad8,
    ]

    # Also check the range 0x1006c100 - 0x1006db53 (346 ptrs, low-addr values in static)
    extra = [0x1006c100 + i * 4 for i in range(10)]
    dat_addrs.extend(extra)

    # Read from live process
    print(f"{'Ghidra Addr':>14s}  {'Live Addr':>14s}  {'Static':>10s}  {'Runtime':>10s}  Note")
    print("-" * 75)

    for gaddr in dat_addrs:
        laddr = gaddr + offset
        val = read_dword(hProc, laddr)
        if val is None:
            print(f"  0x{gaddr:08x}  0x{laddr:08x}  {'0x00000000':>10s}  {'READ FAIL':>10s}")
            continue

        note = ""
        if val == 0:
            note = "still zero"
        elif 0x70000000 <= val < 0x80000000:
            note = "likely DLL API"
        elif 0x60000000 <= val < 0x70000000:
            note = "Themida range?"
        elif live_base <= val < live_base + 0x5cf000:
            note = "self-ref"
        elif val < 0x10000:
            note = "small const"
        else:
            note = f"0x{val:08x}"

        print(f"  0x{gaddr:08x}  0x{laddr:08x}  {'0x00000000':>10s}  0x{val:08x}  {note}")

    kernel32.CloseHandle(hProc)


if __name__ == "__main__":
    main()
