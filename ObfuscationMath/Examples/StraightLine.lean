import ObfuscationMath.Theorems.Recoverability

namespace ObfuscationMath.Examples.StraightLine

open ObfuscationMath.Core.Machine
open ObfuscationMath.Core.ControlState
open ObfuscationMath.Core.CFG
open ObfuscationMath.Core.Abstraction
open ObfuscationMath.Theorems.Recoverability

inductive State where
  | s0
  | s1
  | s2
deriving DecidableEq, Repr

inductive Block where
  | b0
  | b1
  | b2
deriving DecidableEq, Repr

inductive Abs where
  | unit
deriving DecidableEq, Repr

def machine : Machine where
  ConcreteState := State
  Block := Block
  initial := State.s0
  step
    | State.s0 => some State.s1
    | State.s1 => some State.s2
    | State.s2 => none
  block
    | State.s0 => Block.b0
    | State.s1 => Block.b1
    | State.s2 => Block.b2
  blocks := [Block.b0, Block.b1, Block.b2]
  block_mem := by
    intro s
    cases s <;> simp

def abstraction : Abstraction machine where
  AbstractState := Abs
  abstract := fun _ => Abs.unit
  abstractStates := [Abs.unit]
  abstract_mem := by
    intro s
    cases s <;> simp
  representatives := [State.s0, State.s1, State.s2]
  covers_control := by
    intro c hc
    rcases hc with ⟨s, hs⟩
    cases s with
    | s0 =>
        exact ⟨State.s0, by constructor <;> simp [hs]⟩
    | s1 =>
        exact ⟨State.s1, by constructor <;> simp [hs]⟩
    | s2 =>
        exact ⟨State.s2, by constructor <;> simp [hs]⟩
  control_faithful := by
    intro state1 state2 h
    cases state1 <;> cases state2 <;> cases h <;> rfl

instance : DecidableEq machine.Block := by
  change DecidableEq Block
  infer_instance

instance : DecidableEq abstraction.AbstractState := by
  change DecidableEq Abs
  infer_instance

def ctrl := ObfuscationMath.Core.Abstraction.control abstraction.abstract

example : cfgRecoverable abstraction :=
  finite_control_faithful_abstraction_implies_cfg_recoverable abstraction

example :
    graphHasEdge (recoveredGraph abstraction)
      (initialControl abstraction)
      (ctrl State.s1) := by
  have hsemantic :
      semanticEdge abstraction (initialControl abstraction)
        (ctrl State.s1) := by
    exact ⟨State.s0, State.s1, rfl, rfl, rfl⟩
  exact (finite_control_faithful_abstraction_implies_cfg_recoverable abstraction
    (initialControl abstraction) (ctrl State.s1)).2 hsemantic

end ObfuscationMath.Examples.StraightLine
