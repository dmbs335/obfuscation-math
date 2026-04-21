import ObfuscationMath.Theorems.CongruenceRecoverability
import ObfuscationMath.Examples.StraightLine

namespace ObfuscationMath.Examples.CongruenceStraightLine

open ObfuscationMath.Core.Congruence
open ObfuscationMath.Core.CFG
open ObfuscationMath.Theorems.CongruenceRecoverability
open ObfuscationMath.Examples.StraightLine

inductive Class where
  | q0
  | q1
  | q2
deriving DecidableEq, Repr

def congruence : ControlCongruence machine where
  Class := Class
  classOf
    | State.s0 => Class.q0
    | State.s1 => Class.q1
    | State.s2 => Class.q2
  classes := [Class.q0, Class.q1, Class.q2]
  class_mem := by
    intro s
    cases s <;> simp
  representatives := [State.s0, State.s1, State.s2]
  covers_class := by
    intro q hq
    rcases hq with ⟨s, hs⟩
    cases s with
    | s0 =>
        refine ⟨State.s0, ?_⟩
        constructor
        · simp
        · exact hs
    | s1 =>
        refine ⟨State.s1, ?_⟩
        constructor
        · simp
        · exact hs
    | s2 =>
        refine ⟨State.s2, ?_⟩
        constructor
        · simp
        · exact hs
  same_class_same_block := by
    intro state1 state2 h
    cases state1 <;> cases state2 <;> cases h <;> rfl
  step_class_faithful := by
    intro state1 state2 h
    cases state1 <;> cases state2 <;> cases h <;> rfl

instance : DecidableEq congruence.Class := by
  change DecidableEq Class
  infer_instance

example : quotientCfgRecoverable congruence :=
  finite_control_congruence_implies_cfg_recoverable congruence

example :
    graphHasEdge (ObfuscationMath.Core.Congruence.recoveredGraph congruence) Class.q0 Class.q1 := by
  have hsemantic : ObfuscationMath.Core.Congruence.semanticEdge congruence Class.q0 Class.q1 := by
    exact ⟨State.s0, State.s1, rfl, rfl, rfl⟩
  exact (finite_control_congruence_implies_cfg_recoverable congruence Class.q0 Class.q1).2 hsemantic

end ObfuscationMath.Examples.CongruenceStraightLine
