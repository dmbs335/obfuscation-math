import ObfuscationMath.Applied.Packing.MultiStageUnpackerDetection

namespace ObfuscationMath.Applied.Packing.MultiStageDumpCertification

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Applied.Packing.MultiStageUnpacker
open ObfuscationMath.Applied.Packing.MultiStageUnpackerDetection

def revealFreeTrace : Trace MultiPackedVisible -> Prop
  | [] => True
  | act :: rest => eraseRevealNoise act ≠ none ∧ revealFreeTrace rest

def revealStableFrom (src : MultiPackedState) : Prop :=
  ∀ {trace : Trace MultiPackedVisible},
    graphAcceptsTrace multiPackedHostGraph src trace ->
    revealFreeTrace trace

def certifiedDumpPoint (src : MultiPackedState) : Prop :=
  imageStageOf src = MultiImageStage.quiescent ∧ revealStableFrom src

theorem quiescent_edge_preserves_reveal_stability
    {src : MultiPackedState} {act : MultiPackedVisible} {dst : MultiPackedState} :
    observableGraphHasEdge multiPackedHostGraph src act dst ->
    imageStageOf src = MultiImageStage.quiescent ->
    imageStageOf dst = MultiImageStage.quiescent ∧ eraseRevealNoise act ≠ none := by
  intro hedge hsrc
  cases src with
  | stubEntry =>
      cases hsrc
  | stubWritten =>
      cases hsrc
  | stage1OEP =>
      cases hsrc
  | stage2Decoded =>
      cases hsrc
  | finalOEP =>
      rw [observableGraphHasEdge, multiPackedHostGraph] at hedge
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
        exact ⟨rfl, by simp [eraseRevealNoise]⟩
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
        exact ⟨rfl, by simp [eraseRevealNoise]⟩
      rcases List.mem_singleton.mp hedge with h
      cases h
  | payloadBranch =>
      rw [observableGraphHasEdge, multiPackedHostGraph] at hedge
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_singleton.mp hedge with h
      cases h
      exact ⟨rfl, by simp [eraseRevealNoise]⟩
  | halt =>
      rw [observableGraphHasEdge, multiPackedHostGraph] at hedge
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_cons.mp hedge with h | hedge
      · cases h
      rcases List.mem_singleton.mp hedge with h
      cases h

theorem quiescent_graphTrace_is_reveal_free
    {src : MultiPackedState} {trace : Trace MultiPackedVisible} {dst : MultiPackedState} :
    imageStageOf src = MultiImageStage.quiescent ->
    graphTrace multiPackedHostGraph src trace dst ->
    revealFreeTrace trace := by
  induction trace generalizing src dst with
  | nil =>
      intro _ _
      trivial
  | cons act rest ih =>
      intro hsrc htrace
      rcases htrace with ⟨mid, hedge, hrest⟩
      rcases quiescent_edge_preserves_reveal_stability hedge hsrc with ⟨hmid, hvisible⟩
      exact ⟨hvisible, ih hmid hrest⟩

theorem quiescent_states_are_certified
    {src : MultiPackedState} :
    imageStageOf src = MultiImageStage.quiescent ->
    revealStableFrom src := by
  intro hsrc trace htrace
  rcases htrace with ⟨dst, hgraph⟩
  exact quiescent_graphTrace_is_reveal_free hsrc hgraph

theorem stage1OEP_accepts_future_reveal_trace :
    graphAcceptsTrace multiPackedHostGraph MultiPackedState.stage1OEP
      (secondRevealPrefix ++ payloadFallthroughTrace) := by
  exact ⟨MultiPackedState.halt,
    runMultiPackedTrace_sound
      (src := MultiPackedState.stage1OEP)
      (dst := MultiPackedState.halt)
      rfl⟩

theorem future_reveal_trace_is_not_reveal_free :
    ¬ revealFreeTrace (secondRevealPrefix ++ payloadFallthroughTrace) := by
  simp [secondRevealPrefix, payloadFallthroughTrace, revealFreeTrace, eraseRevealNoise]

theorem stage1OEP_is_not_reveal_stable :
    ¬ revealStableFrom MultiPackedState.stage1OEP := by
  intro hstable
  have htrace :
      revealFreeTrace (secondRevealPrefix ++ payloadFallthroughTrace) :=
    hstable stage1OEP_accepts_future_reveal_trace
  exact future_reveal_trace_is_not_reveal_free htrace

theorem stage1OEP_is_not_certified_dump_point :
    ¬ certifiedDumpPoint MultiPackedState.stage1OEP := by
  intro hcert
  exact stage1OEP_is_not_reveal_stable hcert.2

theorem finalOEP_is_certified_dump_point :
    certifiedDumpPoint MultiPackedState.finalOEP := by
  refine ⟨rfl, ?_⟩
  exact quiescent_states_are_certified (src := MultiPackedState.finalOEP) rfl

theorem detected_state_is_certified_dump_point
    {trace : Trace MultiPackedVisible} {q : MultiPackedState} :
    detectFirstFinalQuiescent? trace = some q ->
    certifiedDumpPoint q := by
  intro hdetect
  have hq : imageStageOf q = MultiImageStage.quiescent := by
    exact detectFirstFinalQuiescent_sound hdetect
  exact ⟨hq, quiescent_states_are_certified hq⟩

theorem full_reveal_prefix_detects_certified_dump_point :
    certifiedDumpPoint MultiPackedState.finalOEP := by
  exact detected_state_is_certified_dump_point detectFirstFinalQuiescent_at_final_oep

end ObfuscationMath.Applied.Packing.MultiStageDumpCertification
