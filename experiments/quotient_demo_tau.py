"""
ObfuscationMath: Partition Refinement with Tau Semantics

Same CFF-obfuscated JS function, but now dispatch = tau (invisible noise).
This demonstrates weak observation: tau* ; visible ; tau*

Original JS:
  function check(x) {
    if (x === 0) return "zero";
    else return "nonzero";
  }
"""

from collections import defaultdict


def make_obfuscated_graph_with_tau():
    """
    CFF-obfuscated version with tau/visible classification.

    None = tau (invisible dispatcher noise)
    str  = visible (real observable action)
    """
    return {
        "state_0": [(None,           "state_7")],       # tau: dispatcher
        "state_7": [(None,           "state_3")],       # tau: dispatcher
        "state_3": [("branch",       "state_5"),        # visible: real branch
                    ("branch",       "state_2")],       # visible: real branch
        "state_5": [(None,           "state_6")],       # tau: dispatcher
        "state_6": [("ret_zero",     "HALT")],          # visible: real return
        "state_2": [(None,           "state_4")],       # tau: dispatcher
        "state_4": [("ret_nonzero",  "HALT")],          # visible: real return
        "dead_9":  [(None,           "dead_9")],        # tau: junk self-loop
        "HALT":    [],
    }


def tau_closure(graph, starts):
    """Compute tau* closure from a set of start states."""
    visited = set(starts)
    queue = list(starts)
    while queue:
        node = queue.pop(0)
        for label, dst in graph.get(node, []):
            if label is None and dst not in visited:  # tau edge
                visited.add(dst)
                queue.append(dst)
    return visited


def weak_observe(graph, state):
    """
    Weak observation: tau* ; visible ; tau*

    From state, follow tau edges to get pre-states,
    take one visible step, then follow tau edges again.
    Returns: list of (visible_action, set of post-tau states)
    """
    # Step 1: tau* from start
    pre_states = tau_closure(graph, {state})

    observations = []
    for mid in pre_states:
        for label, dst in graph.get(mid, []):
            if label is not None:  # visible edge
                # Step 2: tau* after visible step
                post_states = tau_closure(graph, {dst})
                observations.append((label, frozenset(post_states)))

    return observations


class WeakPartitionRefinement:
    """Partition refinement using weak (tau-abstracted) observation."""

    def __init__(self, graph):
        self.graph = graph
        self.nodes = list(graph.keys())
        self.partition = {node: 0 for node in self.nodes}
        self.round = 0

    def weak_signature(self, node):
        """Signature based on weak observation (tau* ; visible ; tau*)."""
        obs = weak_observe(self.graph, node)
        # Project targets to partition classes
        projected = set()
        for act, post_states in obs:
            # Use the class of each reachable post-state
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
        print(f"  Round {self.round}: {self.format_partition()}")
        while self.refine():
            self.round += 1
            print(f"  Round {self.round}: {self.format_partition()}")
        print(f"  STABLE after {self.round} rounds\n")
        return self.get_result()

    def format_partition(self):
        groups = defaultdict(list)
        for node, cls in sorted(self.partition.items()):
            groups[cls].append(node)
        parts = []
        for cls in sorted(groups.keys()):
            members = groups[cls]
            parts.append(f"C{cls}={{{', '.join(sorted(members))}}}")
        return "\n            ".join(parts)

    def get_result(self):
        groups = defaultdict(list)
        for node, cls in sorted(self.partition.items()):
            groups[cls].append(node)
        return groups


def main():
    graph = make_obfuscated_graph_with_tau()

    # Show the graph
    print(f"{'='*60}")
    print(f"  CFF-OBFUSCATED GRAPH (with tau/visible classification)")
    print(f"{'='*60}")
    for node, edges in sorted(graph.items()):
        for label, dst in edges:
            label_str = label if label else "tau"
            print(f"  {node} --{label_str}--> {dst}")

    tau_count = sum(1 for edges in graph.values() for l, _ in edges if l is None)
    vis_count = sum(1 for edges in graph.values() for l, _ in edges if l is not None)
    print(f"\n  Total: {len(graph)} nodes, {tau_count} tau edges, {vis_count} visible edges")

    # Show tau closures
    print(f"\n{'='*60}")
    print(f"  TAU CLOSURES (tau* reachable sets)")
    print(f"{'='*60}")
    for node in sorted(graph.keys()):
        closure = tau_closure(graph, {node})
        if len(closure) > 1:
            print(f"  tau*({node}) = {{{', '.join(sorted(closure))}}}")

    # Show weak observations
    print(f"\n{'='*60}")
    print(f"  WEAK OBSERVATIONS (tau* ; visible ; tau*)")
    print(f"{'='*60}")
    for node in sorted(graph.keys()):
        obs = weak_observe(graph, node)
        if obs:
            for act, posts in obs:
                print(f"  {node} =={act}==> {{{', '.join(sorted(posts))}}}")
        else:
            print(f"  {node} ==> (no visible behavior)")

    # Run partition refinement
    print(f"\n{'='*60}")
    print(f"  WEAK PARTITION REFINEMENT (computing M/~o*)")
    print(f"{'='*60}")
    pr = WeakPartitionRefinement(graph)
    groups = pr.run()

    # Show result
    print(f"{'='*60}")
    print(f"  RECOVERED QUOTIENT CLASSES (M/~o*)")
    print(f"{'='*60}")

    semantic_names = {}
    for cls, members in sorted(groups.items()):
        members_sorted = sorted(members)
        # Try to identify what this class represents
        member_set = set(members)

        if member_set == {"HALT"}:
            name = "HALT (terminal)"
        elif "state_3" in member_set and len(member_set) > 1:
            name = "BRANCH POINT (entry + dispatchers merged!)"
        elif "state_6" in member_set or "state_4" in member_set:
            if "state_6" in member_set:
                name = "RETURN ZERO"
            else:
                name = "RETURN NONZERO"
        elif "dead_9" in member_set:
            name = "DEAD CODE"
        elif all(s.startswith("state_") for s in member_set):
            # Check if these are all dispatcher nodes
            has_visible = any(
                label is not None
                for m in member_set
                for label, _ in graph.get(m, [])
            )
            if not has_visible:
                name = "DISPATCHERS (noise, merged!)"
            else:
                name = "SEMANTIC NODE"
        else:
            name = "?"

        semantic_names[cls] = name
        print(f"  Class {cls}: {{{', '.join(members_sorted)}}}")
        print(f"           = {name}")

    # Summary
    print(f"\n{'='*60}")
    print(f"  SUMMARY")
    print(f"{'='*60}")
    print(f"  Before:  {len(graph)} nodes (8 program + 1 halt)")
    print(f"  After:   {len(groups)} equivalence classes")
    print()

    # Show which nodes got merged
    merged_classes = {cls: members for cls, members in groups.items()
                      if len(members) > 1}
    if merged_classes:
        print(f"  MERGED (noise eliminated):")
        for cls, members in merged_classes.items():
            print(f"    {{{', '.join(sorted(members))}}} -> single class")
            print(f"    These states are observationally indistinguishable!")
    else:
        print(f"  No merging occurred (all states distinguishable)")

    # Show the quotient graph edges
    print(f"\n  QUOTIENT GRAPH EDGES:")
    for cls, members in sorted(groups.items()):
        repr_node = sorted(members)[0]
        obs = weak_observe(graph, repr_node)
        for act, posts in obs:
            post_classes = set()
            for p in posts:
                post_classes.add(pr.partition[p])
            for pc in post_classes:
                print(f"    C{cls} =={act}==> C{pc}")

    # Final comparison with original
    print(f"\n{'='*60}")
    print(f"  ORIGINAL vs RECOVERED")
    print(f"{'='*60}")
    print(f"  Original:  entry --branch--> if_zero   --ret_zero--> HALT")
    print(f"             entry --branch--> if_nonzero --ret_nonzero--> HALT")
    print(f"")
    print(f"  The quotient graph has the SAME observable trace language:")
    print(f"    [branch, ret_zero]")
    print(f"    [branch, ret_nonzero]")
    print(f"")
    print(f"  P/~o* RECOVERS THE ORIGINAL SEMANTIC STRUCTURE.")


if __name__ == "__main__":
    main()
