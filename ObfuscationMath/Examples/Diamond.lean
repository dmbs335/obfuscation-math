import ObfuscationMath.Theorems.Recoverability

namespace ObfuscationMath.Examples.Diamond

open ObfuscationMath.Core.Machine
open ObfuscationMath.Core.ControlState
open ObfuscationMath.Core.CFG
open ObfuscationMath.Core.Abstraction
open ObfuscationMath.Theorems.Recoverability

inductive State where
  | entryFalse
  | entryTrue
  | left
  | right
  | exit
deriving DecidableEq, Repr

inductive Block where
  | dispatch
  | left
  | right
  | exit
deriving DecidableEq, Repr

inductive Abs where
  | branchFalse
  | branchTrue
  | done
deriving DecidableEq, Repr

def machine : Machine where
  ConcreteState := State
  Block := Block
  initial := State.entryFalse
  step
    | State.entryFalse => some State.left
    | State.entryTrue => some State.right
    | State.left => some State.exit
    | State.right => some State.exit
    | State.exit => none
  block
    | State.entryFalse => Block.dispatch
    | State.entryTrue => Block.dispatch
    | State.left => Block.left
    | State.right => Block.right
    | State.exit => Block.exit
  blocks := [Block.dispatch, Block.left, Block.right, Block.exit]
  block_mem := by
    intro s
    cases s <;> simp

def abstraction : Abstraction machine where
  AbstractState := Abs
  abstract
    | State.entryFalse => Abs.branchFalse
    | State.entryTrue => Abs.branchTrue
    | State.left => Abs.done
    | State.right => Abs.done
    | State.exit => Abs.done
  abstractStates := [Abs.branchFalse, Abs.branchTrue, Abs.done]
  abstract_mem := by
    intro s
    cases s <;> simp
  representatives :=
    [State.entryFalse, State.entryTrue, State.left, State.right, State.exit]
  covers_control := by
    intro c hc
    rcases hc with ⟨s, hs⟩
    cases s with
    | entryFalse =>
        exact ⟨State.entryFalse, by constructor <;> simp [hs]⟩
    | entryTrue =>
        exact ⟨State.entryTrue, by constructor <;> simp [hs]⟩
    | left =>
        exact ⟨State.left, by constructor <;> simp [hs]⟩
    | right =>
        exact ⟨State.right, by constructor <;> simp [hs]⟩
    | exit =>
        exact ⟨State.exit, by constructor <;> simp [hs]⟩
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
      (ctrl State.entryTrue)
      (ctrl State.right) := by
  have hsemantic :
      semanticEdge abstraction
        (ctrl State.entryTrue)
        (ctrl State.right) := by
    exact ⟨State.entryTrue, State.right, rfl, rfl, rfl⟩
  exact (finite_control_faithful_abstraction_implies_cfg_recoverable abstraction
    (ctrl State.entryTrue)
    (ctrl State.right)).2 hsemantic

end ObfuscationMath.Examples.Diamond
