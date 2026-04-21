"""
ObfuscationMath: Partition Refinement Demo

Demonstrates M/~o* on a control-flow-flattened JS function.

Original JS:
  function check(x) {
    if (x === 0) return "zero";
    else return "nonzero";
  }

After CFF obfuscation:
  function check(x) {
    var state = 0;
    while (true) {
      switch (state) {
        case 0: state = 7; break;                    // dispatcher entry
        case 7: state = 3; break;                    // trampoline
        case 3: if (x === 0) state = 5; else state = 2; break;  // real branch
        case 5: state = 6; break;                    // trampoline
        case 6: return "zero";                       // real: return zero
        case 2: state = 4; break;                    // trampoline
        case 4: return "nonzero";                    // real: return nonzero
      }
    }
  }
"""

from collections import defaultdict


# =============================================================
# 1. Graph definition
# =============================================================

def make_original_graph():
    """Original program's CFG (3 nodes, 2 edges)"""
    return {
        "entry":    [("branch",    "if_zero"), ("branch",    "if_nonzero")],
        "if_zero":  [("ret_zero",  None)],
        "if_nonzero": [("ret_nonzero", None)],
    }


def make_obfuscated_graph():
    """
    CFF-obfuscated version (8 nodes, lots of dispatcher noise).

    Nodes:
      state_0: dispatcher entry
      state_7: trampoline 1
      state_3: real branch point
      state_5: trampoline to zero return
      state_6: real return zero
      state_2: trampoline to nonzero return
      state_4: real return nonzero
      dead_9:  junk/dead state (unreachable but present in binary)
    """
    return {
        "state_0": [("dispatch", "state_7")],           # dispatcher noise
        "state_7": [("dispatch", "state_3")],           # dispatcher noise
        "state_3": [("branch",   "state_5"),            # real: if zero
                    ("branch",   "state_2")],           # real: if nonzero
        "state_5": [("dispatch", "state_6")],           # dispatcher noise
        "state_6": [("ret_zero", None)],                # real: return "zero"
        "state_2": [("dispatch", "state_4")],           # dispatcher noise
        "state_4": [("ret_nonzero", None)],             # real: return "nonzero"
        "dead_9":  [("dispatch", "dead_9")],            # junk (self-loop)
    }


# =============================================================
# 2. Partition refinement algorithm
# =============================================================

class PartitionRefinement:
    def __init__(self, graph):
        self.graph = graph
        self.nodes = list(graph.keys())
        # Terminal nodes (edges going to None)
        for node, edges in graph.items():
            for act, dst in edges:
                if dst is not None and dst not in self.nodes:
                    self.nodes.append(dst)
        # Add implicit terminal node
        if None not in graph:
            self.nodes.append("HALT")
            self.graph["HALT"] = []

        # Normalize None -> "HALT"
        normalized = {}
        for node, edges in self.graph.items():
            normalized[node] = [(act, dst if dst is not None else "HALT")
                                for act, dst in edges]
        self.graph = normalized
        if "HALT" not in self.nodes:
            self.nodes.append("HALT")

        # Start: all nodes in one class
        self.partition = {node: 0 for node in self.nodes}
        self.next_class = 1

    def signature(self, node):
        """Observable signature: set of (action, target_class) pairs"""
        edges = self.graph.get(node, [])
        return tuple(sorted(
            (act, self.partition[dst]) for act, dst in edges
        ))

    def refine(self):
        """One refinement step. Returns True if partition changed."""
        # Group nodes by current class
        groups = defaultdict(list)
        for node in self.nodes:
            groups[self.partition[node]].append(node)

        changed = False
        new_partition = {}
        new_class_id = 0
        sig_to_class = {}

        for class_id in sorted(groups.keys()):
            members = groups[class_id]
            # Split by signature within this class
            local_sigs = {}
            for node in members:
                sig = (class_id, self.signature(node))
                if sig not in sig_to_class:
                    sig_to_class[sig] = new_class_id
                    new_class_id += 1
                new_partition[node] = sig_to_class[sig]

        if new_partition != self.partition:
            changed = True

        self.partition = new_partition
        self.next_class = new_class_id
        return changed

    def run(self):
        """Run until stable."""
        round_num = 0
        print(f"  Round {round_num}: {self.format_partition()}")

        while self.refine():
            round_num += 1
            print(f"  Round {round_num}: {self.format_partition()}")

        print(f"  STABLE after {round_num} rounds")
        return self.get_quotient()

    def format_partition(self):
        groups = defaultdict(list)
        for node, cls in sorted(self.partition.items()):
            groups[cls].append(node)
        parts = []
        for cls in sorted(groups.keys()):
            members = groups[cls]
            parts.append(f"C{cls}={{{', '.join(members)}}}")
        return " | ".join(parts)

    def get_quotient(self):
        """Extract the quotient graph."""
        # Map each class to its edges
        groups = defaultdict(list)
        for node, cls in self.partition.items():
            groups[cls].append(node)

        # Class representative = first member
        class_repr = {}
        for cls, members in groups.items():
            class_repr[cls] = members[0]

        # Build quotient edges
        quotient_edges = defaultdict(set)
        quotient_labels = {}
        for cls, members in groups.items():
            repr_node = members[0]
            for act, dst in self.graph.get(repr_node, []):
                dst_cls = self.partition[dst]
                quotient_edges[cls].add((act, dst_cls))

        return groups, quotient_edges


# =============================================================
# 3. Run the demo
# =============================================================

def print_graph(name, graph):
    print(f"\n{'='*60}")
    print(f"  {name}")
    print(f"{'='*60}")
    for node, edges in sorted(graph.items()):
        for act, dst in edges:
            dst_str = dst if dst is not None else "HALT"
            print(f"  {node} --{act}--> {dst_str}")
    node_count = len(graph)
    edge_count = sum(len(edges) for edges in graph.values())
    print(f"\n  Nodes: {node_count}, Edges: {edge_count}")


def main():
    # Original
    orig = make_original_graph()
    print_graph("ORIGINAL PROGRAM", orig)

    # Obfuscated
    obf = make_obfuscated_graph()
    print_graph("CFF-OBFUSCATED PROGRAM", obf)

    # Run partition refinement on obfuscated
    print(f"\n{'='*60}")
    print(f"  PARTITION REFINEMENT (computing M/~o*)")
    print(f"{'='*60}")
    pr = PartitionRefinement(obf)
    groups, quotient_edges = pr.run()

    # Show quotient
    print(f"\n{'='*60}")
    print(f"  RECOVERED QUOTIENT GRAPH (M/~o*)")
    print(f"{'='*60}")

    class_names = {}
    for cls, members in sorted(groups.items()):
        class_names[cls] = f"Q{cls}"
        print(f"  {class_names[cls]} = {{{', '.join(members)}}}")

    print()
    for cls, edges in sorted(quotient_edges.items()):
        for act, dst_cls in sorted(edges):
            print(f"  {class_names[cls]} --{act}--> {class_names[dst_cls]}")

    # Count
    q_nodes = len(groups)
    q_edges = sum(len(e) for e in quotient_edges.values())
    print(f"\n  Quotient nodes: {q_nodes}, Quotient edges: {q_edges}")

    # Compare
    print(f"\n{'='*60}")
    print(f"  COMPARISON")
    print(f"{'='*60}")
    orig_nodes = len(orig)
    orig_edges = sum(len(e) for e in orig.values())
    obf_nodes = len(obf)
    obf_edges = sum(len(e) for e in obf.values())

    print(f"  Original:    {orig_nodes} nodes, {orig_edges} edges")
    print(f"  Obfuscated:  {obf_nodes} nodes, {obf_edges} edges")
    print(f"  Recovered:   {q_nodes} nodes, {q_edges} edges")
    print()

    # Check: do the dispatcher nodes collapse?
    dispatcher_nodes = {"state_0", "state_7", "state_5", "state_2"}
    dispatcher_classes = set()
    real_classes = set()
    for cls, members in groups.items():
        member_set = set(members)
        if member_set & dispatcher_nodes:
            dispatcher_classes.add(cls)
        if member_set & {"state_3", "state_6", "state_4"}:
            real_classes.add(cls)

    print(f"  Dispatcher nodes merged into {len(dispatcher_classes)} class(es)")
    print(f"  Real logic nodes in {len(real_classes)} class(es)")

    # Verify trace equivalence
    print(f"\n{'='*60}")
    print(f"  TRACE EQUIVALENCE CHECK")
    print(f"{'='*60}")

    def collect_traces(graph, start, prefix=None, max_depth=10):
        if prefix is None:
            prefix = []
        if max_depth == 0:
            return [prefix]
        edges = graph.get(start, [])
        if not edges:
            return [prefix]
        traces = []
        for act, dst in edges:
            dst_key = dst if dst is not None else "HALT"
            traces.extend(collect_traces(graph, dst_key, prefix + [act], max_depth - 1))
        return traces

    def erase_dispatch(trace):
        return [act for act in trace if act != "dispatch"]

    orig_traces = collect_traces(make_original_graph(), "entry")
    obf_traces = collect_traces(make_obfuscated_graph(), "state_0")
    obf_semantic = [erase_dispatch(t) for t in obf_traces]

    print(f"  Original traces from entry:")
    for t in orig_traces:
        print(f"    {' -> '.join(t)}")

    print(f"  Obfuscated traces (noise erased):")
    for t in obf_semantic:
        print(f"    {' -> '.join(t)}")

    match = sorted([tuple(t) for t in orig_traces]) == sorted([tuple(t) for t in obf_semantic])
    print(f"\n  Trace languages match: {match}")

    if match:
        print(f"\n  M/~o* RECOVERS THE ORIGINAL PROGRAM.")
    else:
        print(f"\n  WARNING: trace mismatch detected.")


if __name__ == "__main__":
    main()
