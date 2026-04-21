import ObfuscationMath.Core.Abstraction

namespace ObfuscationMath.Theorems.Recoverability

open ObfuscationMath.Core.Machine
open ObfuscationMath.Core.ControlState
open ObfuscationMath.Core.CFG
open ObfuscationMath.Core.Abstraction

def cfgRecoverable {m : Machine} (a : Abstraction m)
    [DecidableEq m.Block] [DecidableEq a.AbstractState] : Prop :=
  forall src dst,
    graphHasEdge (recoveredGraph a) src dst <-> semanticEdge a src dst

theorem finite_control_faithful_abstraction_implies_cfg_recoverable
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState] :
    cfgRecoverable a := by
  intro src dst
  exact recovered_graph_exact a src dst

def reachableControls {m : Machine} (a : Abstraction m)
    [DecidableEq m.Block] [DecidableEq a.AbstractState] :
    List (ControlState m.Block a.AbstractState) :=
  reachableClosure (recoveredSuccessors a) (controlStates a).length [initialControl a]

def reachableGraph {m : Machine} (a : Abstraction m)
    [DecidableEq m.Block] [DecidableEq a.AbstractState] :
    Graph (ControlState m.Block a.AbstractState) :=
  (reachableControls a).bind fun src =>
    (recoveredSuccessors a src).map fun dst => (src, dst)

theorem reachable_exploration_terminates
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState] :
    Exists fun nodes => reachableControls a = nodes := by
  exact reachableClosure_terminates (recoveredSuccessors a) (controlStates a).length
    [initialControl a]

theorem reachable_graph_sound
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState]
    {src dst : ControlState m.Block a.AbstractState} :
    graphHasEdge (reachableGraph a) src dst ->
    semanticEdge a src dst := by
  intro h
  rw [graphHasEdge] at h
  rcases List.mem_bind.mp h with ⟨src', _, hedge⟩
  rcases List.mem_map.mp hedge with ⟨dst', hdst, hpair⟩
  cases hpair
  exact recovered_successors_sound a hdst

end ObfuscationMath.Theorems.Recoverability
