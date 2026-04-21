import ObfuscationMath.Theorems.Recoverability

namespace ObfuscationMath.Examples.VPCMini

open ObfuscationMath.Core.Machine
open ObfuscationMath.Core.ControlState
open ObfuscationMath.Core.CFG
open ObfuscationMath.Core.Abstraction
open ObfuscationMath.Theorems.Recoverability

inductive State where
  | dispatch0
  | dispatch1
  | dispatchExit
  | halted
deriving DecidableEq, Repr

inductive Block where
  | dispatch
  | halt
deriving DecidableEq, Repr

inductive Abs where
  | v0
  | v1
  | vExit
  | done
deriving DecidableEq, Repr

def machine : Machine where
  ConcreteState := State
  Block := Block
  initial := State.dispatch0
  step
    | State.dispatch0 => some State.dispatch1
    | State.dispatch1 => some State.dispatchExit
    | State.dispatchExit => some State.halted
    | State.halted => none
  block
    | State.dispatch0 => Block.dispatch
    | State.dispatch1 => Block.dispatch
    | State.dispatchExit => Block.dispatch
    | State.halted => Block.halt
  blocks := [Block.dispatch, Block.halt]
  block_mem := by
    intro s
    cases s <;> simp

def abstraction : Abstraction machine where
  AbstractState := Abs
  abstract
    | State.dispatch0 => Abs.v0
    | State.dispatch1 => Abs.v1
    | State.dispatchExit => Abs.vExit
    | State.halted => Abs.done
  abstractStates := [Abs.v0, Abs.v1, Abs.vExit, Abs.done]
  abstract_mem := by
    intro s
    cases s <;> simp
  representatives :=
    [State.dispatch0, State.dispatch1, State.dispatchExit, State.halted]
  covers_control := by
    intro c hc
    rcases hc with ⟨s, hs⟩
    cases s with
    | dispatch0 =>
        exact ⟨State.dispatch0, by constructor <;> simp [hs]⟩
    | dispatch1 =>
        exact ⟨State.dispatch1, by constructor <;> simp [hs]⟩
    | dispatchExit =>
        exact ⟨State.dispatchExit, by constructor <;> simp [hs]⟩
    | halted =>
        exact ⟨State.halted, by constructor <;> simp [hs]⟩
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
    ctrl State.dispatch0 !=
      ctrl State.dispatch1 := by
  decide

example :
    graphHasEdge (recoveredGraph abstraction)
      (ctrl State.dispatch1)
      (ctrl State.dispatchExit) := by
  have hsemantic :
      semanticEdge abstraction
        (ctrl State.dispatch1)
        (ctrl State.dispatchExit) := by
    exact ⟨State.dispatch1, State.dispatchExit, rfl, rfl, rfl⟩
  exact (finite_control_faithful_abstraction_implies_cfg_recoverable abstraction
    (ctrl State.dispatch1)
    (ctrl State.dispatchExit)).2 hsemantic

end ObfuscationMath.Examples.VPCMini
