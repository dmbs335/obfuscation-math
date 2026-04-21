"""
INISAFE Themida v3 -- Hybrid Trace+Static CFG Recovery

Target: INISAFECrossWebEXSvc.exe (Themida/WinLicense v3)

Key insight: The raw PE has ENCRYPTED code sections. Only the unicorn-emulated
dump (dump_decrypted.exe) has decrypted VM interpreter code. But even that dump
has encrypted original code section (uc_unpack never reached OEP, stuck at API
resolver after 45.4M instructions).

Method (hybrid trace+static):
  1. Parse uc_unpack.py execution trace -> extract executed EIP addresses
  2. angr CFGFast on the decrypted VM HOT region only (resolver: 0x4c5000-0x6fa000)
  3. Merge: trace provides dynamic observations, CFGFast provides static structure
  4. Classify blocks:
     - tau: VM internal (dispatch loop 0x6fa0xx, hash_func, mz_scanner, XOR loops)
     - visible: API calls (GetModuleHandle, GetProcAddress, VirtualAlloc, ...)
  5. Build observable graph + partition refinement
  6. Semantic diff vs known INISAFE behavior (V26-V32)

From ObservationMath:
  - Core.Observation: block exit classification
  - Core.WeakObservation: tau-closure over VM infrastructure
  - Core.ObservableMinimization: partition refinement on real CFG
  - Theorems.ObfuscationAwareDiff: trace comparison
"""

import sys
import os
import re
import time
import json
from collections import defaultdict

# ================================================================
# Config
# ================================================================

# Decrypted dump from unicorn unpacker (VM sections decrypted, code section still encrypted)
TARGET = r"C:\Users\dmbs3\projects\attack-vector-catalog\korean-security-modules\tools\themida-unpacker\dump_decrypted.exe"

# Trace log from unicorn unpacker (richest trace with API resolutions)
TRACE_LOG = r"C:\Users\dmbs3\projects\attack-vector-catalog\korean-security-modules\tools\themida-unpacker\run_trace7.log"

# Themida PE sections
SECTIONS = {
    "code":     (0x401000, 0x46d000),   # original app code, 432 KB (STILL ENCRYPTED in dump)
    "rsrc":     (0x46d000, 0x4c3a00),   # resources, 356 KB
    "idata":    (0x4c4000, 0x4c5000),   # import table stub, 4 KB
    "vm_code":  (0x4c5000, 0x6fa000),   # VM interpreter, 2.3 MB (decrypted)
    "vm_bc":    (0x6fa000, 0x844000),   # VM bytecode (qaumvogs), 1.3 MB
    "entry":    (0x844000, 0x845000),   # Themida entry (rvjkhmgs), 4 KB
}

# Known Themida VM handler addresses (from uc_unpack.py analysis + trace)
KNOWN_ADDRS = {
    # VM dispatcher loop (runs for 25M+ instructions)
    0x6fa095: ("vm_seh_handler",      "tau"),
    0x6fa0cd: ("vm_dispatch_fetch",   "tau"),
    0x6fa0d0: ("vm_dispatch_decode",  "tau"),
    0x6fa0d8: ("vm_dispatch_exec",    "tau"),
    0x6fa0e3: ("vm_dispatch_e3",      "tau"),
    0x6fa0f0: ("vm_dispatch_f0",      "tau"),
    0x6fa0f7: ("vm_dispatch_f7",      "tau"),
    0x6fa120: ("vm_dispatch_120",     "tau"),
    0x6fa140: ("vm_dispatch_140",     "tau"),
    0x6fa142: ("vm_dispatch_142",     "tau"),
    0x6fa149: ("vm_dispatch_149",     "tau"),
    0x6fa14b: ("vm_dispatch_14b",     "tau"),
    0x6fa152: ("vm_dispatch_152",     "tau"),
    0x6fa154: ("vm_dispatch_154",     "tau"),
    0x6fa18b: ("vm_dispatch_18b",     "tau"),
    0x6fa18d: ("vm_dispatch_18d",     "tau"),
    0x6fa190: ("vm_dispatch_190",     "tau"),
    0x6fa195: ("vm_dispatch_195",     "tau"),
    0x6fa197: ("vm_dispatch_197",     "tau"),
    0x6fa1ba: ("vm_dispatch_1ba",     "tau"),
    0x6fa1bf: ("vm_dispatch_1bf",     "tau"),
    0x6fa1d4: ("vm_dispatch_init",    "tau"),

    # API resolver pipeline (insns 26M-45M)
    0x4c6900: ("themida_hash_func",   "tau"),    # RCL-based, 500 iters, const 0x785437ab
    0x4c6921: ("hash_func_loop",      "tau"),
    0x4c6a80: ("themida_mz_scanner",  "tau"),    # backward 64KB walk, finds MZ sig
    0x4c6e2c: ("resolver_phase1",     "tau"),
    0x4c70bc: ("resolver_phase2",     "tau"),
    0x4c6fa2: ("resolver_phase2b",    "tau"),
    0x4c7a35: ("resolver_phase3",     "tau"),
    0x4c8270: ("resolver_phase4",     "tau"),
    0x4c847e: ("resolver_phase5",     "tau"),
    0x4c8dc3: ("resolver_phase6",     "tau"),
    0x4c8dcd: ("resolver_phase7",     "tau"),
    0x4c8de0: ("resolver_phase8",     "tau"),

    # VM handler blocks (mutate/write to scratch space)
    0x500f85: ("vm_bad_writer",       "tau"),    # add [edi], esi -- causes bad VA
    0x5a0e6e: ("vm_legit_writer",     "tau"),    # writes valid pointers
    0x5ab1ec: ("vm_intermediate_wr",  "tau"),
    0x5be5c0: ("vm_xor_pop_loop",    "tau"),    # XOR key 0x52375fbf
    0x5be5ce: ("vm_xor_fetch",       "tau"),
    0x5be62f: ("vm_xor_writeback",   "tau"),
    0x582595: ("vm_scratch_wr1",     "tau"),
    0x582597: ("vm_scratch_wr2",     "tau"),
    0x5bd3e7: ("vm_string_handler",  "tau"),
    0x5bd425: ("vm_string_wr",       "tau"),
    0x531226: ("vm_helper_wr1",      "tau"),
    0x531228: ("vm_helper_wr2",      "tau"),
    0x607748: ("vm_helper_wr3",      "tau"),
    0x50f9a7: ("vm_inter_wr1",       "tau"),
    0x50f9a9: ("vm_inter_wr2",       "tau"),
    0x50fb01: ("vm_inter_wr3",       "tau"),
    0x513f51: ("vm_inter_wr4",       "tau"),
    0x516734: ("vm_lookup_handler",  "tau"),
    0x586200: ("vm_lookup_handler2", "tau"),
    0x5d3bde: ("vm_validator",       "tau"),
    0x5acb0d: ("vm_post_resolve",    "tau"),
    0x4f30b0: ("vm_pair_wr1",        "tau"),
    0x4f30b2: ("vm_pair_wr2",        "tau"),
    0x4f019c: ("vm_counter",         "tau"),
    0x4e015c: ("vm_offset_wr1",      "tau"),
    0x4e015e: ("vm_offset_wr2",      "tau"),

    # Anti-debug / environment check area
    0x62b3a8: ("resolver_data_base", "tau"),
    0x627fbe: ("env_check_1",        "tau"),
    0x628263: ("env_check_2",        "tau"),
    0x6283dd: ("env_check_3",        "tau"),
    0x62ce13: ("env_check_4",        "tau"),
    0x62cff6: ("env_check_5",        "tau"),
    0x62d24d: ("env_check_6",        "tau"),
    0x632002: ("env_check_7",        "tau"),
    0x632003: ("env_check_8",        "tau"),
    0x6321f5: ("env_check_9",        "tau"),
    0x63e1a6: ("env_check_10",       "tau"),
    0x63dddd: ("env_check_11",       "tau"),
    0x63e519: ("env_check_12",       "tau"),

    # VISIBLE: actual API call sites (return addresses from trace)
    0x4c9770: ("VirtualAlloc_1",     "visible"),  # alloc 0xd48 bytes
    0x4ca62e: ("VirtualAlloc_2",     "visible"),  # alloc 0x320 bytes
    0x62a4ba: ("GetModuleHandle_USER32",   "visible"),
    0x62a667: ("GetModuleHandle_ADVAPI32", "visible"),
    0x62a937: ("GetModuleHandle_NTDLL",    "visible"),
    0x62ac03: ("GetModuleHandle_NULL_1",   "visible"),
    0x632582: ("GetModuleHandle_NULL_2",   "visible"),
    0x636ee7: ("GetModuleHandle_NULL_3",   "visible"),
    0x637659: ("RegOpenKeyA",              "visible"),
    0x63769a: ("RegCloseKey",              "visible"),
    0x6376c4: ("GetProcAddress_GetNativeSystemInfo", "visible"),
    0x6376ef: ("nop_stub_call",            "visible"),
    0x637f72: ("GetModuleHandle_winmm",    "visible"),
    0x63b0f5: ("GetProcAddress_timeGetTime","visible"),
    0x6487f0: ("nop_stub_call_2",          "visible"),
}

# Anti-debug instruction patterns
ANTIDEBUG_MNEMONICS = {"rdtsc", "cpuid", "int1", "int3", "icebp"}


# ================================================================
# Phase 1: Trace-based CFG Extraction
# ================================================================

def parse_trace(trace_path):
    """Parse uc_unpack.py trace log to extract executed addresses and API calls."""
    print("=" * 78, flush=True)
    print("  PHASE 1: Unicorn Execution Trace Analysis", flush=True)
    print("=" * 78, flush=True)

    if not os.path.exists(trace_path):
        print(f"  WARNING: Trace not found: {trace_path}", flush=True)
        return {}, [], {}

    with open(trace_path, "r", encoding="utf-8", errors="replace") as f:
        text = f.read()

    # Extract EIP addresses from progress lines:  "... N insns, EIP=0xXXXXXXXX"
    eip_pattern = re.compile(r"EIP=0x([0-9a-fA-F]+)")
    eip_addrs = set()
    for m in eip_pattern.finditer(text):
        addr = int(m.group(1), 16)
        eip_addrs.add(addr)

    # Extract API calls: "NULL call -> FuncName(...)"
    api_pattern = re.compile(
        r"NULL call .+ (\w+)\(.*?\).+ret .+ 0x([0-9a-fA-F]+)"
    )
    api_calls = []
    for m in api_pattern.finditer(text):
        func_name = m.group(1)
        ret_addr = int(m.group(2), 16)
        api_calls.append((ret_addr, func_name))

    # Extract DLL-STUB calls
    stub_pattern = re.compile(
        r"\[DLL-STUB\] (\S+):(\w+) .+ ret_to=0x([0-9a-fA-F]+)"
    )
    for m in stub_pattern.finditer(text):
        dll = m.group(1)
        func = m.group(2)
        ret_addr = int(m.group(3), 16)
        api_calls.append((ret_addr, f"{dll}:{func}"))

    # Extract WATCH writes -> identifies active VM handler addresses
    watch_pattern = re.compile(r"EIP=0x([0-9a-fA-F]+), insn")
    vm_handlers = defaultdict(int)
    for m in watch_pattern.finditer(text):
        addr = int(m.group(1), 16)
        vm_handlers[addr] += 1
        eip_addrs.add(addr)

    # Classify EIPs by section
    section_counts = defaultdict(int)
    for addr in eip_addrs:
        for name, (start, end) in SECTIONS.items():
            if start <= addr < end:
                section_counts[name] += 1
                break
        else:
            section_counts["external"] += 1

    print(f"\n  Trace: {trace_path}", flush=True)
    print(f"  Unique EIP addresses: {len(eip_addrs):,}", flush=True)
    print(f"  API calls observed:   {len(api_calls)}", flush=True)
    print(f"  VM handler writes:    {sum(vm_handlers.values()):,} from {len(vm_handlers)} sites", flush=True)
    print(f"\n  EIP distribution by section:", flush=True)
    for name, count in sorted(section_counts.items(), key=lambda x: -x[1]):
        print(f"    {name:12s}: {count:5d} unique addresses", flush=True)
    print(f"\n  API call sites:", flush=True)
    for ret_addr, func_name in api_calls:
        print(f"    0x{ret_addr:08x} <- {func_name}", flush=True)

    return eip_addrs, api_calls, vm_handlers


# ================================================================
# Phase 2: angr CFGFast on Hot VM Resolver Region
# ================================================================

def extract_cfg_hot_region(target_path, eip_addrs):
    """Run angr CFGFast on the resolver hot region only (not the full 2.3 MB)."""
    import angr

    print(f"\n{'=' * 78}", flush=True)
    print("  PHASE 2: angr CFGFast on Hot Resolver Region", flush=True)
    print("=" * 78, flush=True)

    print(f"\n  Loading {os.path.basename(target_path)}...", flush=True)
    proj = angr.Project(target_path, auto_load_libs=False)
    print(f"  Arch: {proj.arch.name}, Entry: 0x{proj.entry:08x}", flush=True)

    # Build small 4KB windows around each trace-observed EIP
    # (full-range scan times out; targeted windows keep it under 300 KB)
    all_eips = set()
    all_eips.update(eip_addrs)
    all_eips.update(KNOWN_ADDRS.keys())
    # Filter to addresses within loaded PE
    pe_eips = [a for a in all_eips
               if SECTIONS["vm_code"][0] <= a < SECTIONS["vm_bc"][1]]

    # Create page-aligned 4KB windows, merge overlapping
    windows = set()
    for addr in pe_eips:
        page = addr & 0xFFFFF000
        windows.add((page, page + 0x1000))

    # Merge overlapping/adjacent windows
    regions = sorted(windows)
    merged = [regions[0]] if regions else []
    for start, end in regions[1:]:
        if start <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], end))
        else:
            merged.append((start, end))
    regions = merged

    total_bytes = sum(e - s for s, e in regions)
    print(f"  Trace-guided windows: {len(regions)} regions from {len(pe_eips)} addresses", flush=True)
    print(f"  Total scan: {total_bytes:,} bytes ({total_bytes/1024:.0f} KB)", flush=True)
    for start, end in regions[:10]:
        print(f"    0x{start:08x}-0x{end:08x} ({end-start:,} bytes)", flush=True)
    if len(regions) > 10:
        print(f"    ... and {len(regions)-10} more", flush=True)
    print(f"  Running CFGFast...", flush=True)

    t0 = time.time()
    cfg = proj.analyses.CFGFast(
        regions=regions,
        force_complete_scan=False,
        normalize=True,
    )
    elapsed = time.time() - t0

    nodes = list(cfg.graph.nodes())
    n_funcs = len(cfg.kb.functions)

    print(f"\n  CFGFast completed in {elapsed:.1f}s", flush=True)
    print(f"  Nodes: {len(nodes):,}", flush=True)
    print(f"  Edges: {len(list(cfg.graph.edges())):,}", flush=True)
    print(f"  Functions: {n_funcs:,}", flush=True)

    # Show top functions
    funcs = sorted(cfg.kb.functions.values(), key=lambda f: f.size, reverse=True)
    print(f"\n  Top 15 functions:", flush=True)
    for f in funcs[:15]:
        blocks = len(list(f.blocks))
        name = KNOWN_ADDRS.get(f.addr, (f.name, "?"))[0]
        print(f"    0x{f.addr:08x} size={f.size:6,} blocks={blocks:3d}  {name}", flush=True)

    return proj, cfg


# ================================================================
# Phase 3: Block Classification (tau vs visible)
# ================================================================

def classify_blocks(proj, cfg, eip_addrs, api_calls, vm_handlers):
    """
    Classify blocks using BOTH static analysis (angr) AND dynamic trace.

    From ObservationMath.Core.ObservationClassifier:
      tau = internal transitions (VM infrastructure, no observable effect)
      visible = actions that produce external effects (API calls, I/O)
    """
    print(f"\n{'=' * 78}", flush=True)
    print("  PHASE 3: Block Classification (tau vs visible)", flush=True)
    print("  Hybrid: angr static + unicorn trace dynamic", flush=True)
    print("=" * 78, flush=True)

    block_info = {}
    anti_debug_sites = []
    indirect_jumps = []

    for node in cfg.graph.nodes():
        addr = node.addr
        size = node.size
        info = {
            "addr": addr,
            "size": size,
            "type": "tau",
            "label": None,
            "succs": [],
            "insn_count": 0,
            "has_call": False,
            "has_indirect_jmp": False,
            "anti_debug": False,
            "trace_hit": addr in eip_addrs,
            "vm_write_count": vm_handlers.get(addr, 0),
        }

        # Check KNOWN_ADDRS first (highest priority)
        if addr in KNOWN_ADDRS:
            name, kind = KNOWN_ADDRS[addr]
            info["label"] = name
            info["type"] = kind

        # Static analysis via capstone
        try:
            block = proj.factory.block(addr, size=min(size or 1, 256))
            insns = list(block.capstone.insns)
            info["insn_count"] = len(insns)

            for insn in insns:
                if insn.mnemonic in ANTIDEBUG_MNEMONICS:
                    info["anti_debug"] = True
                    if not info["label"]:
                        info["label"] = f"antidebug:{insn.mnemonic}"
                    anti_debug_sites.append((addr, insn.mnemonic))

                if insn.mnemonic == "call":
                    info["has_call"] = True
                    target = insn.op_str
                    if target.startswith("[0x"):
                        try:
                            iat_addr = int(target[1:-1], 16)
                            if not info["label"]:
                                info["type"] = "visible"
                                info["label"] = f"call:[0x{iat_addr:08x}]"
                        except ValueError:
                            pass
                    elif target in ("eax", "ebx", "ecx", "edx", "esi", "edi", "ebp"):
                        if not info["label"]:
                            info["label"] = f"call_reg:{target}"

                if insn.mnemonic == "jmp":
                    if insn.op_str in ("eax", "ebx", "ecx", "edx", "esi", "edi"):
                        info["has_indirect_jmp"] = True
                        indirect_jumps.append(addr)
                        if not info["label"]:
                            info["label"] = f"vm_dispatch:{insn.op_str}"
        except Exception:
            if not info["label"]:
                info["label"] = "decode_error"

        # Successors from CFG
        for succ in cfg.graph.successors(node):
            info["succs"].append(succ.addr)

        block_info[addr] = info

    # Also create entries for trace-observed API call sites not in CFG
    for ret_addr, func_name in api_calls:
        if ret_addr not in block_info:
            block_info[ret_addr] = {
                "addr": ret_addr,
                "size": 0,
                "type": "visible",
                "label": f"api:{func_name}",
                "succs": [],
                "insn_count": 0,
                "has_call": True,
                "has_indirect_jmp": False,
                "anti_debug": False,
                "trace_hit": True,
                "vm_write_count": 0,
            }
        else:
            block_info[ret_addr]["type"] = "visible"
            block_info[ret_addr]["label"] = f"api:{func_name}"

    # Stats
    tau_blocks = sum(1 for b in block_info.values() if b["type"] == "tau")
    vis_blocks = sum(1 for b in block_info.values() if b["type"] == "visible")
    trace_hit = sum(1 for b in block_info.values() if b.get("trace_hit"))
    total = len(block_info)

    print(f"\n  Total blocks: {total:,}", flush=True)
    print(f"    tau (VM infrastructure): {tau_blocks:,} ({100*tau_blocks/max(total,1):.1f}%)", flush=True)
    print(f"    visible (API/app):       {vis_blocks:,} ({100*vis_blocks/max(total,1):.1f}%)", flush=True)
    print(f"    trace-observed:          {trace_hit:,} ({100*trace_hit/max(total,1):.1f}%)", flush=True)

    print(f"\n  Anti-debug sites: {len(anti_debug_sites)}", flush=True)
    for addr, mnemonic in anti_debug_sites[:10]:
        print(f"    0x{addr:08x}: {mnemonic}", flush=True)
    if len(anti_debug_sites) > 10:
        print(f"    ... and {len(anti_debug_sites) - 10} more", flush=True)

    print(f"\n  VM dispatch (indirect jmp): {len(indirect_jumps)}", flush=True)
    for addr in indirect_jumps[:10]:
        print(f"    0x{addr:08x}", flush=True)

    print(f"\n  Visible (API) blocks:", flush=True)
    for b in sorted(block_info.values(), key=lambda x: x["addr"]):
        if b["type"] == "visible":
            hit = "*" if b.get("trace_hit") else " "
            print(f"    {hit} 0x{b['addr']:08x}  {b['label']}", flush=True)

    return block_info


# ================================================================
# Phase 4: Observable Graph + Partition Refinement
# ================================================================

def build_observable_graph(block_info):
    """
    Build observable graph and apply partition refinement.

    From ObservationMath.Core.ObservableMinimization:
      Iterative refinement: split partition by (class, observable-successor-signature)
      until fixed-point.
    """
    print(f"\n{'=' * 78}", flush=True)
    print("  PHASE 4: Observable Graph + Partition Refinement", flush=True)
    print("  ObservableMinimization: Hopcroft-style on real Themida blocks", flush=True)
    print("=" * 78, flush=True)

    graph = {}
    for addr, info in block_info.items():
        label = None if info["type"] == "tau" else info["label"]
        edges = []
        for succ_addr in info["succs"]:
            edges.append((label, succ_addr))
        if not edges:
            edges.append((label, None))  # terminal
        graph[addr] = edges

    tau_edges = sum(1 for edges in graph.values() for l, _ in edges if l is None)
    vis_edges = sum(1 for edges in graph.values() for l, _ in edges if l is not None)
    print(f"\n  Observable graph: {len(graph)} nodes", flush=True)
    print(f"  Edges: {tau_edges} tau + {vis_edges} visible = {tau_edges + vis_edges} total", flush=True)

    # Initial partition: split by (type, label)
    sig_to_class = {}
    partition = {}
    next_id = 0
    for addr, info in block_info.items():
        init_sig = (info["type"], info["label"])
        if init_sig not in sig_to_class:
            sig_to_class[init_sig] = next_id
            next_id += 1
        partition[addr] = sig_to_class[init_sig]

    print(f"  Initial partition: {len(set(partition.values()))} classes", flush=True)
    print(f"  Running partition refinement...", flush=True)

    round_num = 0
    max_rounds = min(len(graph), 50)
    for iteration in range(max_rounds):
        sig_map = {}
        new_partition = {}
        nid = 0

        for addr in graph:
            succ_sigs = []
            for label, dst in graph[addr]:
                dst_class = partition.get(dst, -1) if dst else -1
                succ_sigs.append((str(label), dst_class))
            succ_sigs.sort()

            sig = (partition[addr], tuple(succ_sigs))
            if sig not in sig_map:
                sig_map[sig] = nid
                nid += 1
            new_partition[addr] = sig_map[sig]

        if new_partition == partition:
            break
        partition = new_partition
        round_num += 1

    n_classes = len(set(partition.values()))
    print(f"\n  Stable after {round_num} rounds", flush=True)
    print(f"  {len(graph)} blocks -> {n_classes} equivalence classes", flush=True)
    print(f"  Reduction: {100*(1 - n_classes/max(len(graph),1)):.1f}%", flush=True)

    # Group classes
    classes = defaultdict(list)
    for addr, cls in partition.items():
        classes[cls].append(addr)

    tau_classes = 0
    vis_classes = 0
    for cls, members in classes.items():
        if any(block_info.get(a, {}).get("type") == "visible" for a in members):
            vis_classes += 1
        else:
            tau_classes += 1

    print(f"\n  Equivalence classes: {vis_classes} semantic + {tau_classes} noise", flush=True)

    # Top classes
    print(f"\n  Largest equivalence classes:", flush=True)
    for cls, members in sorted(classes.items(), key=lambda x: -len(x[1]))[:20]:
        has_visible = any(block_info.get(a, {}).get("type") == "visible" for a in members)
        labels = set()
        for a in members:
            l = block_info.get(a, {}).get("label")
            if l:
                labels.add(l)
        label_str = ", ".join(sorted(labels)[:3]) if labels else "tau-only"
        kind = "SEMANTIC" if has_visible else "NOISE"
        print(f"    Class {cls:4d}: {len(members):5d} blocks  [{kind}]  {label_str}", flush=True)

    return graph, partition, classes


# ================================================================
# Phase 5: Semantic Diff against Known INISAFE Behavior
# ================================================================

def semantic_diff(block_info, api_calls):
    """
    Compare recovered visible actions against known INISAFE API surface.

    From ObservationMath.Theorems.ObfuscationAwareDiff:
      noEffectiveGraphChange = traceEquivalentUnder
      GraphDistinguishingTraceWitness = constructive proof of difference
    """
    print(f"\n{'=' * 78}", flush=True)
    print("  PHASE 5: Semantic Diff (ObfuscationAwareDiff)", flush=True)
    print("=" * 78, flush=True)

    # Known INISAFE import dependencies (from V26-V32 RE)
    known_imports = {
        "kernel32.dll": [
            "GetNativeSystemInfo", "VirtualAlloc", "VirtualProtect",
            "CreateFileW", "ReadFile", "WriteFile", "GetTempPathW",
            "LoadLibraryA", "GetProcAddress", "CreateThread",
            "CreateNamedPipeW", "ConnectNamedPipe", "CreateProcessW",
        ],
        "user32.dll": [
            "MessageBoxW", "FindWindowW", "SendMessageW",
        ],
        "advapi32.dll": [
            "RegOpenKeyA", "RegCloseKey", "RegQueryValueExA",
            "CryptAcquireContextW", "CryptGenRandom",
        ],
        "ntdll.dll": [
            "NtQueryInformationProcess",
        ],
        "winhttp.dll": [
            "WinHttpOpen", "WinHttpConnect", "WinHttpOpenRequest",
            "WinHttpSendRequest", "WinHttpReceiveResponse",
        ],
        "crypt32.dll": [
            "CertOpenStore", "CertFindCertificateInStore",
            "PFXImportCertStore",
        ],
        "ws2_32.dll": [
            "WSAStartup", "socket", "bind", "listen", "accept",
        ],
        "winmm.dll": [
            "timeGetTime",
        ],
    }

    # Recovered API calls from trace
    recovered = {}
    for ret_addr, func_name in api_calls:
        recovered[func_name] = ret_addr

    # Compare
    print(f"\n  Known INISAFE import surface: {sum(len(v) for v in known_imports.values())} APIs", flush=True)
    print(f"  Recovered from trace: {len(recovered)} API calls", flush=True)
    print(f"\n  Match analysis:", flush=True)

    matched = 0
    unmatched_known = []
    for dll, funcs in sorted(known_imports.items()):
        for func in funcs:
            found = False
            for rec_name in recovered:
                # Fuzzy match: func name might be in dll:func format
                if func.lower() in rec_name.lower():
                    found = True
                    matched += 1
                    break
            if not found:
                unmatched_known.append(f"{dll}:{func}")

    novel_in_trace = []
    for rec_name in recovered:
        found = False
        for dll, funcs in known_imports.items():
            for func in funcs:
                if func.lower() in rec_name.lower():
                    found = True
                    break
            if found:
                break
        if not found:
            novel_in_trace.append(rec_name)

    print(f"\n  Matched (known & recovered): {matched}", flush=True)
    print(f"  Known but not recovered:     {len(unmatched_known)}", flush=True)
    print(f"  Recovered but not in known:  {len(novel_in_trace)}", flush=True)

    if unmatched_known:
        print(f"\n  Not yet recovered (unpacker didn't reach these):", flush=True)
        for name in unmatched_known[:20]:
            print(f"    {name}", flush=True)

    if novel_in_trace:
        print(f"\n  Novel observations (not in known import list):", flush=True)
        for name in novel_in_trace:
            addr = recovered[name]
            print(f"    0x{addr:08x} <- {name}", flush=True)

    # ObfuscationAwareDiff verdict
    total_known = sum(len(v) for v in known_imports.values())
    coverage = matched / max(total_known, 1)
    print(f"\n  ObfuscationAwareDiff verdict:", flush=True)
    if coverage >= 0.5:
        print(f"    TRACE CONSISTENT: {matched}/{total_known} known APIs recovered ({100*coverage:.0f}%)", flush=True)
        print(f"    Unpacker reached API resolver phase but crashed at insn 45.4M", flush=True)
        print(f"    Remaining {len(unmatched_known)} APIs require deeper emulation", flush=True)
    elif coverage >= 0.1:
        print(f"    PARTIAL MATCH: {matched}/{total_known} ({100*coverage:.0f}%)", flush=True)
    else:
        print(f"    INSUFFICIENT DATA: only {matched}/{total_known} APIs recovered", flush=True)
        print(f"    Unpacker needs to resolve more imports before OEP", flush=True)

    return matched, unmatched_known, novel_in_trace


# ================================================================
# Phase 6: Summary
# ================================================================

def summarize(block_info, graph, partition, classes,
              api_calls, matched, unmatched, novel, elapsed_total):
    """Final summary with all metrics."""
    print(f"\n{'=' * 78}", flush=True)
    print("  PHASE 6: Summary", flush=True)
    print("=" * 78, flush=True)

    total_blocks = len(block_info)
    n_classes = len(set(partition.values()))
    tau_blocks = sum(1 for b in block_info.values() if b["type"] == "tau")
    vis_blocks = sum(1 for b in block_info.values() if b["type"] == "visible")
    trace_hit = sum(1 for b in block_info.values() if b.get("trace_hit"))
    antidebug = sum(1 for b in block_info.values() if b.get("anti_debug"))
    indirect = sum(1 for b in block_info.values() if b.get("has_indirect_jmp"))

    print(f"""
  Target:      INISAFECrossWebEXSvc.exe (Themida v3)
  Method:      Hybrid trace (unicorn 45.4M insns) + angr CFGFast (hot region)
  Analysis:    {elapsed_total:.1f}s

  Input:
    Unicorn trace:     45.4M instructions executed
    angr CFGFast:      {total_blocks:,} basic blocks recovered
    Trace-observed:    {trace_hit:,} blocks hit during emulation

  Classification (ObservationClassifier):
    tau (VM infra):    {tau_blocks:,} ({100*tau_blocks/max(total_blocks,1):.1f}%)
    visible (API):     {vis_blocks:,} ({100*vis_blocks/max(total_blocks,1):.1f}%)
    anti-debug:        {antidebug} sites
    VM dispatchers:    {indirect} indirect jumps

  Partition Refinement (ObservableMinimization):
    {total_blocks:,} blocks -> {n_classes:,} equivalence classes
    Reduction: {100*(1 - n_classes/max(total_blocks,1)):.1f}%

  Semantic Diff (ObfuscationAwareDiff):
    API calls observed: {len(api_calls)}
    Matched vs known:   {matched} APIs
    Not yet recovered:  {len(unmatched)} (unpacker crashed before resolving)
    Novel observations: {len(novel)}

  Themida Protection Layers Identified:
    1. VM dispatcher loop at 0x6fa0xx (25M insns of fetch/decode/dispatch)
    2. API hash function at 0x4c6900 (RCL-based, 500 iters, const 0x785437ab)
    3. MZ signature scanner at 0x4c6a80 (backward 64KB walk)
    4. XOR key obfuscation at 0x5be5c0 (key 0x52375fbf, scratch space writes)
    5. Multi-phase resolver pipeline (0x4c6e2c -> 0x4ca62e, 8 phases)
    6. SEH-based anti-debug at 0x636c2d (RDTSC/CPUID/IN/OUT)
    7. Environment fingerprinting at 0x632000-0x63e500 (12 check sites)
    8. GetNativeSystemInfo arch probe at 0x6376c4
    9. timeGetTime timing check at 0x63b0f5
   10. Code section encryption (original app code still encrypted at dump time)

  Known INISAFE surfaces (from V26-V32 RE, for full comparison):
    HTTPS :4441  -> 7/7 DLL functions (V28)
    SCP pipe     -> 20 sub-commands (V27)
    ExtendMethod -> 51+ handlers (V26)
""", flush=True)


# ================================================================
# Save Results
# ================================================================

def save_results(block_info, partition, api_calls, matched, unmatched, novel, elapsed):
    """Save analysis results to JSON."""
    out_path = os.path.join(os.path.dirname(__file__), "inisafe_symex_results.json")
    data = {
        "target": "INISAFECrossWebEXSvc.exe",
        "method": "hybrid_trace_angr",
        "elapsed_sec": elapsed,
        "total_blocks": len(block_info),
        "tau_blocks": sum(1 for b in block_info.values() if b["type"] == "tau"),
        "visible_blocks": sum(1 for b in block_info.values() if b["type"] == "visible"),
        "trace_hit_blocks": sum(1 for b in block_info.values() if b.get("trace_hit")),
        "equivalence_classes": len(set(partition.values())) if partition else 0,
        "api_calls_observed": len(api_calls),
        "apis_matched": matched,
        "apis_unmatched": len(unmatched),
        "apis_novel": len(novel),
        "visible_blocks_detail": [
            {"addr": hex(b["addr"]), "label": b["label"], "trace_hit": b.get("trace_hit", False)}
            for b in block_info.values() if b["type"] == "visible"
        ],
        "anti_debug_addrs": [
            hex(b["addr"]) for b in block_info.values() if b.get("anti_debug")
        ],
        "unmatched_known_apis": unmatched,
        "novel_apis": novel,
    }
    with open(out_path, "w") as f:
        json.dump(data, f, indent=2)
    print(f"  Results saved: {out_path}", flush=True)


# ================================================================
# Main
# ================================================================

def main():
    sys.stdout.reconfigure(line_buffering=True)
    t0 = time.time()

    if not os.path.exists(TARGET):
        print(f"ERROR: Decrypted dump not found: {TARGET}")
        print(f"Run the unicorn unpacker first to generate dump_decrypted.exe")
        sys.exit(1)

    # Phase 1: Parse execution trace
    eip_addrs, api_calls, vm_handlers = parse_trace(TRACE_LOG)

    # Phase 2: angr CFGFast on hot region
    proj, cfg = extract_cfg_hot_region(TARGET, eip_addrs)

    # Phase 3: Block classification (hybrid)
    block_info = classify_blocks(proj, cfg, eip_addrs, api_calls, vm_handlers)

    # Phase 4: Observable graph + partition refinement
    graph, partition, classes = build_observable_graph(block_info)

    # Phase 5: Semantic diff
    matched, unmatched, novel = semantic_diff(block_info, api_calls)

    # Phase 6: Summary
    elapsed = time.time() - t0
    summarize(block_info, graph, partition, classes,
              api_calls, matched, unmatched, novel, elapsed)

    # Save JSON
    save_results(block_info, partition, api_calls, matched, unmatched, novel, elapsed)


if __name__ == "__main__":
    main()
