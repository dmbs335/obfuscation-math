import ObfuscationMath.Theorems.Recoverability

namespace ObfuscationMath.Examples.LoopOnce

open ObfuscationMath.Core.Machine
open ObfuscationMath.Core.ControlState
open ObfuscationMath.Core.CFG
open ObfuscationMath.Core.Abstraction
open ObfuscationMath.Theorems.Recoverability

inductive State where
  | entry
  | loopStart
  | loopDone
  | exit
deriving DecidableEq, Repr

inductive Block where
  | entry
  | loop
  | exit
deriving DecidableEq, Repr

inductive Abs where
  | warmup
  | remainingOne
  | remainingZero
  | done
deriving DecidableEq, Repr

def machine : Machine where
  ConcreteState := State
  Block := Block
  initial := State.entry
  step
    | State.entry => some State.loopStart
    | State.loopStart => some State.loopDone
    | State.loopDone => some State.exit
    | State.exit => none
  block
    | State.entry => Block.entry
    | State.loopStart => Block.loop
    | State.loopDone => Block.loop
    | State.exit => Block.exit
  blocks := [Block.entry, Block.loop, Block.exit]
  block_mem := by
    intro s
    cases s <;> simp

def abstraction : Abstraction machine where
  AbstractState := Abs
  abstract
    | State.entry => Abs.warmup
    | State.loopStart => Abs.remainingOne
    | State.loopDone => Abs.remainingZero
    | State.exit => Abs.done
  abstractStates := [Abs.warmup, Abs.remainingOne, Abs.remainingZero, Abs.done]
  abstract_mem := by
    intro s
    cases s <;> simp
  representatives := [State.entry, State.loopStart, State.loopDone, State.exit]
  covers_control := by
    intro c hc
    rcases hc with ⟨s, hs⟩
    cases s with
    | entry =>
        exact ⟨State.entry, by constructor <;> simp [hs]⟩
    | loopStart =>
        exact ⟨State.loopStart, by constructor <;> simp [hs]⟩
    | loopDone =>
        exact ⟨State.loopDone, by constructor <;> simp [hs]⟩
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
      (ctrl State.loopStart)
      (ctrl State.loopDone) := by
  have hsemantic :
      semanticEdge abstraction
        (ctrl State.loopStart)
        (ctrl State.loopDone) := by
    exact ⟨State.loopStart, State.loopDone, rfl, rfl, rfl⟩
  exact (finite_control_faithful_abstraction_implies_cfg_recoverable abstraction
    (ctrl State.loopStart)
    (ctrl State.loopDone)).2 hsemantic

end ObfuscationMath.Examples.LoopOnce
