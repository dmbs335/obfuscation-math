import ObfuscationMath.Core.Abstraction
import ObfuscationMath.Core.Congruence

namespace ObfuscationMath.Theorems.CongruenceRecoverability

open ObfuscationMath.Core.Machine
open ObfuscationMath.Core.ControlState
open ObfuscationMath.Core.CFG
open ObfuscationMath.Core.Abstraction
open ObfuscationMath.Core.Congruence

def quotientCfgRecoverable {m : Machine} (c : ControlCongruence m)
    [DecidableEq c.Class] : Prop :=
  forall src dst,
    graphHasEdge (recoveredGraph c) src dst <-> semanticEdge c src dst

theorem finite_control_congruence_implies_cfg_recoverable
    {m : Machine}
    (c : ControlCongruence m)
    [DecidableEq c.Class] :
    quotientCfgRecoverable c := by
  intro src dst
  exact recovered_graph_exact c src dst

def reachableClasses {m : Machine} (c : ControlCongruence m)
    [DecidableEq c.Class] : List c.Class :=
  reachableClosure (recoveredSuccessors c) c.classes.length [initialClass c]

def reachableGraph {m : Machine} (c : ControlCongruence m)
    [DecidableEq c.Class] : Graph c.Class :=
  (reachableClasses c).bind fun src =>
    (recoveredSuccessors c src).map fun dst => (src, dst)

theorem reachable_exploration_terminates
    {m : Machine}
    (c : ControlCongruence m)
    [DecidableEq c.Class] :
    Exists fun nodes => reachableClasses c = nodes := by
  exact reachableClosure_terminates (recoveredSuccessors c) c.classes.length
    [initialClass c]

theorem reachable_graph_sound
    {m : Machine}
    (c : ControlCongruence m)
    [DecidableEq c.Class]
    {src dst : c.Class} :
    graphHasEdge (reachableGraph c) src dst ->
    semanticEdge c src dst := by
  intro h
  rw [graphHasEdge] at h
  rcases List.mem_bind.mp h with ⟨src', _, hedge⟩
  rcases List.mem_map.mp hedge with ⟨dst', hdst, hpair⟩
  cases hpair
  exact recovered_successors_sound c hdst

def congruenceOfAbstraction {m : Machine} (a : Abstraction m) :
    ControlCongruence m where
  Class := ControlState m.Block a.AbstractState
  classOf := control a.abstract
  classes := controlStates a
  class_mem := control_mem_controlStates a
  representatives := a.representatives
  covers_class := by
    intro q hq
    exact a.covers_control q hq
  same_class_same_block := by
    intro s1 s2 h
    exact congrArg ControlState.block h
  step_class_faithful := by
    intro s1 s2 h
    exact a.control_faithful h

instance abstractionCongruenceDecidableEq
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState] :
    DecidableEq (congruenceOfAbstraction a).Class := by
  change DecidableEq (ControlState m.Block a.AbstractState)
  infer_instance

theorem abstraction_recoverability_is_congruence_recoverability
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState] :
    quotientCfgRecoverable (congruenceOfAbstraction a) := by
  exact finite_control_congruence_implies_cfg_recoverable (congruenceOfAbstraction a)

end ObfuscationMath.Theorems.CongruenceRecoverability
