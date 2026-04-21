import ObfuscationMath.Core.InterproceduralMachine
import ObfuscationMath.Core.Abstraction
import ObfuscationMath.Core.CFG
import ObfuscationMath.Theorems.InterproceduralRecoverability

namespace ObfuscationMath.Examples.InterproceduralQuotientToy

open ObfuscationMath.Core.ControlState
open ObfuscationMath.Core.Abstraction
open ObfuscationMath.Core.CFG
open ObfuscationMath.Core.InterproceduralMachine
open ObfuscationMath.Theorems.InterproceduralRecoverability

inductive Procedure where
  | a
  | b
  | halt
deriving DecidableEq, Repr

inductive ProgramPoint where
  | aEntry
  | aCallLeft
  | aAfterLeft
  | aCallRight
  | aAfterRight
  | bEntry
  | bBody
  | bExit
  | halt
deriving DecidableEq, Repr

inductive ReturnSite where
  | aAfterLeft
  | aAfterRight
deriving DecidableEq, Repr

inductive ContextSummary where
  | top
  | fromLeft
  | fromRight
deriving DecidableEq, Repr

inductive ConcreteState where
  | aEntry
  | aCallLeft
  | bEntryFromLeft
  | bBodyFromLeft
  | bExitFromLeft
  | aAfterLeft
  | aCallRight
  | bEntryFromRight
  | bBodyFromRight
  | bExitFromRight
  | aAfterRight
  | halt
deriving DecidableEq, Repr

def currentPoint : ConcreteState -> ProgramPoint
  | ConcreteState.aEntry => ProgramPoint.aEntry
  | ConcreteState.aCallLeft => ProgramPoint.aCallLeft
  | ConcreteState.bEntryFromLeft => ProgramPoint.bEntry
  | ConcreteState.bBodyFromLeft => ProgramPoint.bBody
  | ConcreteState.bExitFromLeft => ProgramPoint.bExit
  | ConcreteState.aAfterLeft => ProgramPoint.aAfterLeft
  | ConcreteState.aCallRight => ProgramPoint.aCallRight
  | ConcreteState.bEntryFromRight => ProgramPoint.bEntry
  | ConcreteState.bBodyFromRight => ProgramPoint.bBody
  | ConcreteState.bExitFromRight => ProgramPoint.bExit
  | ConcreteState.aAfterRight => ProgramPoint.aAfterRight
  | ConcreteState.halt => ProgramPoint.halt

def callStack : ConcreteState -> List ReturnSite
  | ConcreteState.bEntryFromLeft
  | ConcreteState.bBodyFromLeft
  | ConcreteState.bExitFromLeft => [ReturnSite.aAfterLeft]
  | ConcreteState.bEntryFromRight
  | ConcreteState.bBodyFromRight
  | ConcreteState.bExitFromRight => [ReturnSite.aAfterRight]
  | _ => []

def currentProcedure : ProgramPoint -> Procedure
  | ProgramPoint.bEntry
  | ProgramPoint.bBody
  | ProgramPoint.bExit => Procedure.b
  | ProgramPoint.halt => Procedure.halt
  | _ => Procedure.a

def interproceduralStep : ConcreteState -> Option ConcreteState
  | ConcreteState.aEntry => some ConcreteState.aCallLeft
  | ConcreteState.aCallLeft => some ConcreteState.bEntryFromLeft
  | ConcreteState.bEntryFromLeft => some ConcreteState.bBodyFromLeft
  | ConcreteState.bBodyFromLeft => some ConcreteState.bExitFromLeft
  | ConcreteState.bExitFromLeft => some ConcreteState.aAfterLeft
  | ConcreteState.aAfterLeft => some ConcreteState.aCallRight
  | ConcreteState.aCallRight => some ConcreteState.bEntryFromRight
  | ConcreteState.bEntryFromRight => some ConcreteState.bBodyFromRight
  | ConcreteState.bBodyFromRight => some ConcreteState.bExitFromRight
  | ConcreteState.bExitFromRight => some ConcreteState.aAfterRight
  | ConcreteState.aAfterRight => some ConcreteState.halt
  | ConcreteState.halt => none

def programPoints : List ProgramPoint :=
  [ ProgramPoint.aEntry
  , ProgramPoint.aCallLeft
  , ProgramPoint.aAfterLeft
  , ProgramPoint.aCallRight
  , ProgramPoint.aAfterRight
  , ProgramPoint.bEntry
  , ProgramPoint.bBody
  , ProgramPoint.bExit
  , ProgramPoint.halt
  ]

theorem programPoint_mem (s : ConcreteState) :
    currentPoint s ∈ programPoints := by
  cases s <;> simp [programPoints, currentPoint]

def procedureSemanticEdge (src dst : Procedure) : Prop :=
  Exists fun s =>
    Exists fun t =>
      currentProcedure (currentPoint s) = src /\
      interproceduralStep s = some t /\
      currentProcedure (currentPoint t) = dst

theorem procedure_level_collapse_of_callee_internals :
    currentProcedure (currentPoint ConcreteState.bEntryFromLeft) =
      currentProcedure (currentPoint ConcreteState.bBodyFromLeft) := by
  rfl

theorem procedure_level_has_only_callee_self_edge_for_internal_b_step :
    procedureSemanticEdge Procedure.b Procedure.b := by
  exact
    ⟨ConcreteState.bEntryFromLeft, ConcreteState.bBodyFromLeft, rfl, rfl, rfl⟩

theorem point_only_control_faithfulness_impossible :
    ¬ ∀ {s1 s2 : ConcreteState},
        currentPoint s1 = currentPoint s2 ->
        Option.map currentPoint (interproceduralStep s1) =
          Option.map currentPoint (interproceduralStep s2) := by
  intro h
  have hsame :
      currentPoint ConcreteState.bExitFromLeft =
        currentPoint ConcreteState.bExitFromRight := by
    rfl
  have hstep := h hsame
  simp [interproceduralStep, currentPoint] at hstep

def interMachine : InterproceduralMachine where
  ConcreteState := ConcreteState
  Point := ProgramPoint
  Frame := ReturnSite
  initial := ConcreteState.aEntry
  step := interproceduralStep
  currentPoint := currentPoint
  callStack := callStack
  points := programPoints
  point_mem := programPoint_mem

instance : DecidableEq interMachine.Point := by
  change DecidableEq ProgramPoint
  infer_instance

def contextSummary : ConcreteState -> ContextSummary
  | ConcreteState.bEntryFromLeft
  | ConcreteState.bBodyFromLeft
  | ConcreteState.bExitFromLeft => ContextSummary.fromLeft
  | ConcreteState.bEntryFromRight
  | ConcreteState.bBodyFromRight
  | ConcreteState.bExitFromRight => ContextSummary.fromRight
  | _ => ContextSummary.top

def concreteStates : List ConcreteState :=
  [ ConcreteState.aEntry
  , ConcreteState.aCallLeft
  , ConcreteState.bEntryFromLeft
  , ConcreteState.bBodyFromLeft
  , ConcreteState.bExitFromLeft
  , ConcreteState.aAfterLeft
  , ConcreteState.aCallRight
  , ConcreteState.bEntryFromRight
  , ConcreteState.bBodyFromRight
  , ConcreteState.bExitFromRight
  , ConcreteState.aAfterRight
  , ConcreteState.halt
  ]

theorem concreteState_mem (s : ConcreteState) :
    s ∈ concreteStates := by
  cases s <;> simp [concreteStates]

def callContextAbstraction : InterproceduralAbstraction interMachine where
  AbstractState := ContextSummary
  abstract := contextSummary
  abstractStates := [ContextSummary.top, ContextSummary.fromLeft, ContextSummary.fromRight]
  abstract_mem := by
    intro s
    cases s <;> simp [contextSummary]
  representatives := concreteStates
  covers_control := by
    intro c hc
    rcases hc with ⟨s, hs⟩
    exact ⟨s, concreteState_mem s, hs⟩
  control_faithful := by
    intro s1 s2 hcontrol
    cases s1 <;> cases s2 <;> cases hcontrol <;> rfl

instance : DecidableEq (toMachine interMachine).Block := by
  change DecidableEq ProgramPoint
  infer_instance

instance : DecidableEq callContextAbstraction.AbstractState := by
  change DecidableEq ContextSummary
  infer_instance

def bEntryFromLeftControl : ControlState ProgramPoint ContextSummary :=
  ObfuscationMath.Core.Abstraction.control
    (m := toMachine interMachine)
    contextSummary
    ConcreteState.bEntryFromLeft

def bEntryFromRightControl : ControlState ProgramPoint ContextSummary :=
  ObfuscationMath.Core.Abstraction.control
    (m := toMachine interMachine)
    contextSummary
    ConcreteState.bEntryFromRight

def bExitFromLeftControl : ControlState ProgramPoint ContextSummary :=
  ObfuscationMath.Core.Abstraction.control
    (m := toMachine interMachine)
    contextSummary
    ConcreteState.bExitFromLeft

def bExitFromRightControl : ControlState ProgramPoint ContextSummary :=
  ObfuscationMath.Core.Abstraction.control
    (m := toMachine interMachine)
    contextSummary
    ConcreteState.bExitFromRight

def aAfterLeftControl : ControlState ProgramPoint ContextSummary :=
  ObfuscationMath.Core.Abstraction.control
    (m := toMachine interMachine)
    contextSummary
    ConcreteState.aAfterLeft

def aAfterRightControl : ControlState ProgramPoint ContextSummary :=
  ObfuscationMath.Core.Abstraction.control
    (m := toMachine interMachine)
    contextSummary
    ConcreteState.aAfterRight

theorem global_quotient_separates_b_entry_contexts :
    bEntryFromLeftControl ≠ bEntryFromRightControl := by
  simp [bEntryFromLeftControl, bEntryFromRightControl,
    ObfuscationMath.Core.Abstraction.control, currentPoint, contextSummary]

theorem global_quotient_separates_b_exit_contexts :
    bExitFromLeftControl ≠ bExitFromRightControl := by
  simp [bExitFromLeftControl, bExitFromRightControl,
    ObfuscationMath.Core.Abstraction.control, currentPoint, contextSummary]

theorem global_cfg_has_left_internal_callee_edge :
    graphHasEdge (recoveredGraph callContextAbstraction)
      bEntryFromLeftControl
      (ObfuscationMath.Core.Abstraction.control
        (m := toMachine interMachine)
        contextSummary
        ConcreteState.bBodyFromLeft) := by
  apply (recovered_graph_exact callContextAbstraction _ _).2
  exact ⟨ConcreteState.bEntryFromLeft, ConcreteState.bBodyFromLeft, rfl, rfl, rfl⟩

theorem global_cfg_has_right_internal_callee_edge :
    graphHasEdge (recoveredGraph callContextAbstraction)
      bEntryFromRightControl
      (ObfuscationMath.Core.Abstraction.control
        (m := toMachine interMachine)
        contextSummary
        ConcreteState.bBodyFromRight) := by
  apply (recovered_graph_exact callContextAbstraction _ _).2
  exact ⟨ConcreteState.bEntryFromRight, ConcreteState.bBodyFromRight, rfl, rfl, rfl⟩

theorem global_cfg_has_left_return_edge :
    graphHasEdge (recoveredGraph callContextAbstraction)
      bExitFromLeftControl aAfterLeftControl := by
  apply (recovered_graph_exact callContextAbstraction _ _).2
  exact ⟨ConcreteState.bExitFromLeft, ConcreteState.aAfterLeft, rfl, rfl, rfl⟩

theorem global_cfg_has_right_return_edge :
    graphHasEdge (recoveredGraph callContextAbstraction)
      bExitFromRightControl aAfterRightControl := by
  apply (recovered_graph_exact callContextAbstraction _ _).2
  exact ⟨ConcreteState.bExitFromRight, ConcreteState.aAfterRight, rfl, rfl, rfl⟩

theorem interprocedural_global_cfg_is_recoverable :
    globalCfgRecoverable callContextAbstraction := by
  exact
    finite_call_context_faithful_abstraction_implies_global_cfg_recoverable
      callContextAbstraction

end ObfuscationMath.Examples.InterproceduralQuotientToy
