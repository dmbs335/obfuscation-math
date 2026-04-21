"""
ObfuscationMath: Real-world JS Obfuscation Recovery

This simulates the CFG of a real javascript-obfuscator.com output.

Original function:
  function login(user, pass) {
    if (!user) return "error";
    var hash = md5(pass);
    if (hash === stored) return "ok";
    log("failed: " + user);
    return "denied";
  }

After javascript-obfuscator with:
  - controlFlowFlattening: true
  - deadCodeInjection: true
  - stringArray: true
  - selfDefending: true
"""

from collections import defaultdict


def make_original_cfg():
    """
    Original login() CFG — 6 nodes, clean logic.

    entry -> check_user -> [error_return | hash_pass]
    hash_pass -> check_hash -> [ok_return | log_and_deny]
    log_and_deny -> denied_return
    """
    return {
        "entry":          [("check_user",    "check_user")],
        "check_user":     [("branch_empty",  "error_return"),
                           ("branch_valid",  "hash_pass")],
        "error_return":   [("ret_error",     "HALT")],
        "hash_pass":      [("call_md5",      "check_hash")],
        "check_hash":     [("branch_match",  "ok_return"),
                           ("branch_fail",   "log_and_deny")],
        "ok_return":      [("ret_ok",        "HALT")],
        "log_and_deny":   [("call_log",      "denied_return")],
        "denied_return":  [("ret_denied",    "HALT")],
        "HALT":           [],
    }


def make_obfuscated_cfg():
    """
    javascript-obfuscator output CFG — 27 nodes

    Obfuscation applied:
    1. Control flow flattening (switch dispatcher)
    2. Dead code injection (3 unreachable blocks)
    3. Opaque predicates (always-true/false branches)
    4. String array indirection (string decode trampolines)
    5. Self-defending integrity check (anti-tamper preamble)

    tau = dispatcher transition, string decode, integrity check, opaque predicate
    visible = real program logic (check, branch, call, return)
    """
    return {
        # ---- Self-defending preamble (anti-tamper) ----
        "selfdef_entry":    [(None,             "selfdef_check")],
        "selfdef_check":    [(None,             "selfdef_ok")],      # integrity check (always passes)
        "selfdef_ok":       [(None,             "dispatch_init")],

        # ---- Dispatcher core ----
        "dispatch_init":    [(None,             "switch_0")],
        "switch_0":         [(None,             "str_decode_1")],     # -> check_user block

        # ---- String decode trampoline 1 (decodes "user") ----
        "str_decode_1":     [(None,             "str_resolve_1")],
        "str_resolve_1":    [(None,             "real_check_user")],

        # ---- Real: check if user is empty ----
        "real_check_user":  [("check_user",     "opaque_1")],

        # ---- Opaque predicate 1 (always true -> real branch) ----
        "opaque_1":         [(None,             "real_branch_user")],  # always-true path
        # (false path would go to dead code, but it's never taken)

        "real_branch_user": [("branch_empty",   "switch_err"),
                             ("branch_valid",   "switch_hash")],

        # ---- Dispatcher -> error return ----
        "switch_err":       [(None,             "str_decode_2")],
        "str_decode_2":     [(None,             "real_ret_error")],
        "real_ret_error":   [("ret_error",      "HALT")],

        # ---- Dispatcher -> hash computation ----
        "switch_hash":      [(None,             "str_decode_3")],
        "str_decode_3":     [(None,             "real_hash")],
        "real_hash":        [("call_md5",       "switch_check")],

        # ---- Dispatcher -> hash comparison ----
        "switch_check":     [(None,             "opaque_2")],

        # ---- Opaque predicate 2 ----
        "opaque_2":         [(None,             "real_check_hash")],

        "real_check_hash":  [("branch_match",   "switch_ok"),
                             ("branch_fail",    "switch_log")],

        # ---- Dispatcher -> ok return ----
        "switch_ok":        [(None,             "real_ret_ok")],
        "real_ret_ok":      [("ret_ok",         "HALT")],

        # ---- Dispatcher -> log + deny ----
        "switch_log":       [(None,             "str_decode_4")],
        "str_decode_4":     [(None,             "real_log")],
        "real_log":         [("call_log",       "switch_deny")],
        "switch_deny":      [(None,             "real_ret_denied")],
        "real_ret_denied":  [("ret_denied",     "HALT")],

        # ---- Dead code injection (unreachable) ----
        "dead_block_1":     [(None,             "dead_block_2")],
        "dead_block_2":     [("fake_call",      "dead_block_3")],     # looks like real code
        "dead_block_3":     [(None,             "dead_block_1")],     # loops back

        # ---- Terminal ----
        "HALT":             [],
    }


def tau_closure(graph, starts):
    visited = set(starts)
    queue = list(starts)
    while queue:
        node = queue.pop(0)
        for label, dst in graph.get(node, []):
            if label is None and dst not in visited:
                visited.add(dst)
                queue.append(dst)
    return visited


def weak_observe(graph, state):
    pre_states = tau_closure(graph, {state})
    observations = []
    for mid in pre_states:
        for label, dst in graph.get(mid, []):
            if label is not None:
                post_states = tau_closure(graph, {dst})
                observations.append((label, frozenset(post_states)))
    return observations


class WeakPartitionRefinement:
    def __init__(self, graph):
        self.graph = graph
        self.nodes = list(graph.keys())
        self.partition = {node: 0 for node in self.nodes}
        self.round = 0

    def weak_signature(self, node):
        obs = weak_observe(self.graph, node)
        projected = set()
        for act, post_states in obs:
            post_classes = frozenset(self.partition[s] for s in post_states)
            projected.add((act, post_classes))
        return frozenset(projected)

    def refine(self):
        groups = defaultdict(list)
        for node in self.nodes:
            groups[self.partition[node]].append(node)

        new_partition = {}
        new_class_id = 0
        sig_to_class = {}

        for class_id in sorted(groups.keys()):
            members = groups[class_id]
            for node in members:
                sig = (class_id, self.weak_signature(node))
                if sig not in sig_to_class:
                    sig_to_class[sig] = new_class_id
                    new_class_id += 1
                new_partition[node] = sig_to_class[sig]

        changed = new_partition != self.partition
        self.partition = new_partition
        return changed

    def run(self):
        print(f"  Round {self.round}: {self.num_classes()} classes")
        while self.refine():
            self.round += 1
            print(f"  Round {self.round}: {self.num_classes()} classes")
        print(f"  STABLE after {self.round} rounds\n")
        return self.get_result()

    def num_classes(self):
        return len(set(self.partition.values()))

    def get_result(self):
        groups = defaultdict(list)
        for node, cls in sorted(self.partition.items()):
            groups[cls].append(node)
        return groups


def classify_node(node, members, graph):
    """Heuristic labeling for display."""
    member_set = set(members)

    # Check if any member has visible edges
    has_visible = False
    visible_acts = set()
    for m in members:
        for label, _ in graph.get(m, []):
            if label is not None:
                has_visible = True
                visible_acts.add(label)

    # Check if all members are tau-only
    all_tau = all(
        all(label is None for label, _ in graph.get(m, []))
        for m in members
    )

    if member_set == {"HALT"}:
        return "HALT"
    if "HALT" in member_set:
        return "TERMINAL (HALT + dead code)"
    if not has_visible and all_tau:
        return "NOISE (dispatchers/trampolines/opaque predicates)"
    if visible_acts:
        acts = ", ".join(sorted(visible_acts))
        return f"SEMANTIC ({acts})"
    return "?"


def main():
    orig = make_original_cfg()
    obf = make_obfuscated_cfg()

    # ---- Original ----
    print(f"{'='*70}")
    print(f"  ORIGINAL login() CFG")
    print(f"{'='*70}")
    for node, edges in sorted(orig.items()):
        for act, dst in edges:
            print(f"  {node} --{act}--> {dst}")
    orig_nodes = len([n for n in orig if n != "HALT"])
    orig_edges = sum(len(e) for e in orig.values())
    print(f"\n  {orig_nodes} nodes, {orig_edges} edges")

    # ---- Obfuscated ----
    print(f"\n{'='*70}")
    print(f"  OBFUSCATED login() CFG  (javascript-obfuscator style)")
    print(f"{'='*70}")
    tau_nodes = []
    vis_nodes = []
    dead_nodes = []
    for node, edges in sorted(obf.items()):
        for label, dst in edges:
            label_str = label if label else "tau"
            print(f"  {node} --{label_str}--> {dst}")
        if node.startswith("dead_"):
            dead_nodes.append(node)
        elif all(l is None for l, _ in edges) and edges:
            tau_nodes.append(node)
        elif any(l is not None for l, _ in edges):
            vis_nodes.append(node)

    tau_count = sum(1 for edges in obf.values() for l, _ in edges if l is None)
    vis_count = sum(1 for edges in obf.values() for l, _ in edges if l is not None)
    print(f"\n  {len(obf)} nodes ({tau_count} tau edges, {vis_count} visible edges)")
    print(f"  Noise nodes: {len(tau_nodes)} (dispatchers, string decode, opaque predicates)")
    print(f"  Dead nodes:  {len(dead_nodes)} (injected dead code)")
    print(f"  Real nodes:  {len(vis_nodes)} (actual program logic)")

    # ---- Partition refinement ----
    print(f"\n{'='*70}")
    print(f"  WEAK PARTITION REFINEMENT  (computing M/~o*)")
    print(f"{'='*70}")
    pr = WeakPartitionRefinement(obf)
    groups = pr.run()

    # ---- Results ----
    print(f"{'='*70}")
    print(f"  RECOVERED EQUIVALENCE CLASSES")
    print(f"{'='*70}")

    semantic_classes = 0
    noise_classes = 0

    for cls, members in sorted(groups.items()):
        members_sorted = sorted(members)
        label = classify_node(cls, members, obf)

        if "NOISE" in label or "TERMINAL" in label or "HALT" in label:
            noise_classes += 1
        else:
            semantic_classes += 1

        print(f"\n  Class {cls}: {label}")
        for m in members_sorted:
            marker = ""
            if m.startswith("dead_"):
                marker = "  [dead code]"
            elif m.startswith("selfdef"):
                marker = "  [anti-tamper]"
            elif m.startswith("str_"):
                marker = "  [string decode]"
            elif m.startswith("opaque"):
                marker = "  [opaque predicate]"
            elif m.startswith("switch") or m.startswith("dispatch"):
                marker = "  [dispatcher]"
            print(f"    - {m}{marker}")

    # ---- Quotient graph ----
    print(f"\n{'='*70}")
    print(f"  QUOTIENT GRAPH (M/~o*)")
    print(f"{'='*70}")

    # Build class labels
    class_labels = {}
    for cls, members in sorted(groups.items()):
        label = classify_node(cls, members, obf)
        if "NOISE" in label:
            class_labels[cls] = "NOISE"
        elif "TERMINAL" in label or "HALT" in label:
            class_labels[cls] = "HALT"
        else:
            # Extract actions
            acts = set()
            for m in members:
                for l, _ in obf.get(m, []):
                    if l is not None:
                        acts.add(l)
            class_labels[cls] = "/".join(sorted(acts)) if acts else "?"

    edge_count = 0
    for cls, members in sorted(groups.items()):
        repr_node = sorted(members)[0]
        obs = weak_observe(obf, repr_node)
        seen = set()
        for act, posts in obs:
            post_classes = set()
            for p in posts:
                post_classes.add(pr.partition[p])
            for pc in sorted(post_classes):
                edge_key = (cls, act, pc)
                if edge_key not in seen:
                    seen.add(edge_key)
                    print(f"  [{class_labels[cls]}] =={act}==> [{class_labels[pc]}]")
                    edge_count += 1

    # ---- Final comparison ----
    print(f"\n{'='*70}")
    print(f"  COMPARISON")
    print(f"{'='*70}")
    print(f"  Original:    {orig_nodes} semantic nodes, {orig_edges} edges")
    print(f"  Obfuscated:  {len(obf)} nodes ({tau_count} tau + {vis_count} visible edges)")
    print(f"  Recovered:   {len(groups)} classes ({semantic_classes} semantic + {noise_classes} noise)")
    print(f"               {edge_count} quotient edges")

    # ---- Trace comparison ----
    print(f"\n{'='*70}")
    print(f"  TRACE LANGUAGE COMPARISON")
    print(f"{'='*70}")

    def collect_visible_traces(graph, start, max_depth=15, prefix=None):
        if prefix is None:
            prefix = []
        if max_depth == 0:
            return [prefix] if prefix else []
        closure = tau_closure(graph, {start})
        traces = []
        has_visible = False
        for mid in closure:
            for label, dst in graph.get(mid, []):
                if label is not None:
                    has_visible = True
                    if dst == "HALT" or dst is None:
                        traces.append(prefix + [label])
                    else:
                        traces.extend(
                            collect_visible_traces(graph, dst, max_depth - 1, prefix + [label]))
        if not has_visible and prefix:
            traces.append(prefix)
        return traces

    def collect_orig_traces(graph, start, max_depth=15, prefix=None):
        if prefix is None:
            prefix = []
        if max_depth == 0:
            return [prefix] if prefix else []
        edges = graph.get(start, [])
        if not edges:
            return [prefix] if prefix else []
        traces = []
        for act, dst in edges:
            if dst == "HALT" or dst is None:
                traces.append(prefix + [act])
            else:
                traces.extend(collect_orig_traces(graph, dst, max_depth - 1, prefix + [act]))
        return traces

    orig_traces = collect_orig_traces(orig, "entry")
    obf_traces = collect_visible_traces(obf, "selfdef_entry")

    print(f"\n  Original traces (from entry):")
    for t in sorted(orig_traces):
        print(f"    {' -> '.join(t)}")

    print(f"\n  Recovered traces (from obfuscated, noise erased):")
    for t in sorted(obf_traces):
        print(f"    {' -> '.join(t)}")

    orig_set = set(tuple(t) for t in orig_traces)
    obf_set = set(tuple(t) for t in obf_traces)

    if orig_set == obf_set:
        print(f"\n  TRACE LANGUAGES ARE IDENTICAL.")
        print(f"\n  P/~o* PERFECTLY RECOVERS THE ORIGINAL SEMANTICS.")
    else:
        print(f"\n  Original only: {orig_set - obf_set}")
        print(f"  Obfuscated only: {obf_set - orig_set}")


if __name__ == "__main__":
    main()
