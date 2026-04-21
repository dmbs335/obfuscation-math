import ObfuscationMath.Theorems.ObservationPolicySoundness

namespace ObfuscationMath.Examples.ObservationPolicySoundnessToy

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservationClassifier
open ObfuscationMath.Theorems.ObservationPolicySoundness

inductive RawOp where
  | resolve
  | helper
deriving DecidableEq, Repr

inductive VisibleAct where
  | helperVisible
deriving DecidableEq, Repr

inductive SemanticPhase where
  | resolving
  | payload
  | helperInternal
deriving DecidableEq, Repr

inductive ResolveState where
  | beforeResolve
  | afterResolve
deriving DecidableEq, Repr

def resolveFailureStep : ResolveState -> List (RawEdge RawOp ResolveState)
  | ResolveState.beforeResolve => [(RawOp.resolve, ResolveState.afterResolve)]
  | ResolveState.afterResolve => []

def resolveFailureClassify :
    ResolveState -> RawOp -> ResolveState -> Option VisibleAct
  | ResolveState.beforeResolve, RawOp.resolve, ResolveState.afterResolve => none
  | _, _, _ => none

def resolveFailureProject : ResolveState -> SemanticPhase
  | ResolveState.beforeResolve => SemanticPhase.resolving
  | ResolveState.afterResolve => SemanticPhase.payload

def resolveFailureMachine : ClassifiedStepMachine where
  ConcreteState := ResolveState
  Raw := RawOp
  Visible := VisibleAct
  SemanticState := SemanticPhase
  initial := ResolveState.beforeResolve
  step := resolveFailureStep
  classify := resolveFailureClassify
  project := resolveFailureProject
  semanticStates :=
    [SemanticPhase.resolving, SemanticPhase.payload, SemanticPhase.helperInternal]
  semantic_state_mem := by
    intro s
    cases s with
    | beforeResolve =>
        exact List.mem_cons.mpr (Or.inl rfl)
    | afterResolve =>
        exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  states := [ResolveState.beforeResolve, ResolveState.afterResolve]
  state_mem := by
    intro s
    cases s with
    | beforeResolve =>
        exact List.mem_cons.mpr (Or.inl rfl)
    | afterResolve =>
        exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))

instance : DecidableEq resolveFailureMachine.ConcreteState := by
  change DecidableEq ResolveState
  infer_instance

instance : DecidableEq resolveFailureMachine.Visible := by
  change DecidableEq VisibleAct
  infer_instance

instance : DecidableEq resolveFailureMachine.SemanticState := by
  change DecidableEq SemanticPhase
  infer_instance

theorem api_resolve_hidden_as_tau_blocks_sound_local_policy :
    ¬ Nonempty (LocalObservationPolicyBuilder resolveFailureMachine) := by
  refine visible_as_tau_overmerge_witness_blocks_sound_local_policy
    (m := resolveFailureMachine)
    (src := ResolveState.beforeResolve)
    (raw := RawOp.resolve)
    (dst := ResolveState.afterResolve)
    ?_ ?_ ?_
  · exact List.mem_singleton.mpr rfl
  · simp [resolveFailureMachine, resolveFailureClassify]
  · simp [resolveFailureMachine, resolveFailureProject]

inductive HelperState where
  | helperStart
  | helperDone
deriving DecidableEq, Repr

def helperVisibilityStep : HelperState -> List (RawEdge RawOp HelperState)
  | HelperState.helperStart => [(RawOp.helper, HelperState.helperDone)]
  | HelperState.helperDone => []

def helperVisibilityClassify :
    HelperState -> RawOp -> HelperState -> Option VisibleAct
  | HelperState.helperStart, RawOp.helper, HelperState.helperDone =>
      some VisibleAct.helperVisible
  | _, _, _ => none

def helperVisibilityProject : HelperState -> SemanticPhase
  | HelperState.helperStart => SemanticPhase.helperInternal
  | HelperState.helperDone => SemanticPhase.helperInternal

def helperVisibilityMachine : ClassifiedStepMachine where
  ConcreteState := HelperState
  Raw := RawOp
  Visible := VisibleAct
  SemanticState := SemanticPhase
  initial := HelperState.helperStart
  step := helperVisibilityStep
  classify := helperVisibilityClassify
  project := helperVisibilityProject
  semanticStates :=
    [SemanticPhase.resolving, SemanticPhase.payload, SemanticPhase.helperInternal]
  semantic_state_mem := by
    intro s
    cases s with
    | helperStart =>
        exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
    | helperDone =>
        exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  states := [HelperState.helperStart, HelperState.helperDone]
  state_mem := by
    intro s
    cases s with
    | helperStart =>
        exact List.mem_cons.mpr (Or.inl rfl)
    | helperDone =>
        exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))

instance : DecidableEq helperVisibilityMachine.ConcreteState := by
  change DecidableEq HelperState
  infer_instance

instance : DecidableEq helperVisibilityMachine.Visible := by
  change DecidableEq VisibleAct
  infer_instance

instance : DecidableEq helperVisibilityMachine.SemanticState := by
  change DecidableEq SemanticPhase
  infer_instance

def intendedHelperGraph : ObservableGraph SemanticPhase VisibleAct := []

theorem internal_helper_marked_visible_blocks_sound_policy :
    ¬ (Exists fun p : LocalObservationPolicyBuilder helperVisibilityMachine =>
      p.semanticGraph = intendedHelperGraph) := by
  refine tau_as_visible_undermerge_witness_blocks_sound_policy_for_graph
    (m := helperVisibilityMachine)
    (g := intendedHelperGraph)
    (src := HelperState.helperStart)
    (raw := RawOp.helper)
    (dst := HelperState.helperDone)
    (act := VisibleAct.helperVisible)
    ?_ ?_ ?_
  · exact List.mem_singleton.mpr rfl
  · simp [helperVisibilityMachine, helperVisibilityClassify]
  · intro h
    cases h

end ObfuscationMath.Examples.ObservationPolicySoundnessToy
