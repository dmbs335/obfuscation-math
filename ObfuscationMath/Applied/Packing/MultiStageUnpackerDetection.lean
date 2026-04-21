import ObfuscationMath.Applied.Packing.MultiStageUnpacker

namespace ObfuscationMath.Applied.Packing.MultiStageUnpackerDetection

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Applied.Packing.MultiStageUnpacker

def stepMultiPacked? : MultiPackedState -> MultiPackedVisible -> Option MultiPackedState
  | MultiPackedState.stubEntry, MultiPackedVisible.writeStage1 => some MultiPackedState.stubWritten
  | MultiPackedState.stubWritten, MultiPackedVisible.jumpStage1 => some MultiPackedState.stage1OEP
  | MultiPackedState.stage1OEP, MultiPackedVisible.decryptStage2 => some MultiPackedState.stage2Decoded
  | MultiPackedState.stage2Decoded, MultiPackedVisible.jumpFinal => some MultiPackedState.finalOEP
  | MultiPackedState.finalOEP, MultiPackedVisible.branch => some MultiPackedState.payloadBranch
  | MultiPackedState.finalOEP, MultiPackedVisible.ret => some MultiPackedState.halt
  | MultiPackedState.payloadBranch, MultiPackedVisible.ret => some MultiPackedState.halt
  | _, _ => none

def runMultiPackedTrace? : MultiPackedState -> Trace MultiPackedVisible -> Option MultiPackedState
  | s, [] => some s
  | s, act :: rest =>
      match stepMultiPacked? s act with
      | none => none
      | some s' => runMultiPackedTrace? s' rest

def firstFinalQuiescentState? : MultiPackedState -> Trace MultiPackedVisible -> Option MultiPackedState
  | s, trace =>
      if imageStageOf s = MultiImageStage.quiescent then
        some s
      else
        match trace with
        | [] => none
        | act :: rest =>
            match stepMultiPacked? s act with
            | none => none
            | some s' => firstFinalQuiescentState? s' rest

def detectFirstFinalQuiescent? : Trace MultiPackedVisible -> Option MultiPackedState :=
  firstFinalQuiescentState? MultiPackedState.stubEntry

theorem stepMultiPacked_sound
    {src : MultiPackedState} {act : MultiPackedVisible} {dst : MultiPackedState} :
    stepMultiPacked? src act = some dst ->
    observableGraphHasEdge multiPackedHostGraph src act dst := by
  intro h
  rw [observableGraphHasEdge, multiPackedHostGraph]
  cases src <;> cases act <;> cases dst <;> simp [stepMultiPacked?] at h
  · exact List.mem_cons_self _ _
  · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_singleton_self _))))))

theorem runMultiPackedTrace_sound
    {src : MultiPackedState} {trace : Trace MultiPackedVisible} {dst : MultiPackedState} :
    runMultiPackedTrace? src trace = some dst ->
    graphTrace multiPackedHostGraph src trace dst := by
  induction trace generalizing src dst with
  | nil =>
      intro h
      simpa [runMultiPackedTrace?, graphTrace] using h
  | cons act rest ih =>
      intro h
      cases hstep : stepMultiPacked? src act with
      | none =>
          simp [runMultiPackedTrace?, hstep] at h
      | some mid =>
          have hrest : runMultiPackedTrace? mid rest = some dst := by
            simpa [runMultiPackedTrace?, hstep] using h
          have hedge : observableGraphHasEdge multiPackedHostGraph src act mid :=
            stepMultiPacked_sound hstep
          exact ⟨mid, hedge, ih hrest⟩

theorem firstFinalQuiescentState_sound
    {src : MultiPackedState} {trace : Trace MultiPackedVisible} {q : MultiPackedState} :
    firstFinalQuiescentState? src trace = some q ->
    imageStageOf q = MultiImageStage.quiescent := by
  induction trace generalizing src q with
  | nil =>
      by_cases hstage : imageStageOf src = MultiImageStage.quiescent
      · simp [firstFinalQuiescentState?, hstage]
        intro hq
        cases hq
        exact hstage
      · simp [firstFinalQuiescentState?, hstage]
  | cons act rest ih =>
      by_cases hstage : imageStageOf src = MultiImageStage.quiescent
      · simp [firstFinalQuiescentState?, hstage]
        intro hq
        cases hq
        exact hstage
      · cases hstep : stepMultiPacked? src act with
        | none =>
            simp [firstFinalQuiescentState?, hstage, hstep]
        | some next =>
            simp [firstFinalQuiescentState?, hstage, hstep]
            intro h
            exact ih h

theorem detectFirstFinalQuiescent_sound
    {trace : Trace MultiPackedVisible} {q : MultiPackedState} :
    detectFirstFinalQuiescent? trace = some q ->
    imageStageOf q = MultiImageStage.quiescent := by
  exact firstFinalQuiescentState_sound (src := MultiPackedState.stubEntry)

theorem runMultiPackedTrace_nil :
    runMultiPackedTrace? MultiPackedState.stubEntry [] = some MultiPackedState.stubEntry := by
  rfl

theorem runMultiPackedTrace_after_first_reveal :
    runMultiPackedTrace? MultiPackedState.stubEntry firstRevealPrefix =
      some MultiPackedState.stage1OEP := by
  rfl

theorem runMultiPackedTrace_after_full_reveal :
    runMultiPackedTrace? MultiPackedState.stubEntry fullRevealPrefix =
      some MultiPackedState.finalOEP := by
  rfl

theorem detectFirstFinalQuiescent_nil :
    detectFirstFinalQuiescent? [] = none := by
  rfl

theorem detectFirstFinalQuiescent_after_first_reveal :
    detectFirstFinalQuiescent? firstRevealPrefix = none := by
  rfl

theorem detectFirstFinalQuiescent_at_final_oep :
    detectFirstFinalQuiescent? fullRevealPrefix = some MultiPackedState.finalOEP := by
  rfl

theorem detectFirstFinalQuiescent_branch_trace :
    detectFirstFinalQuiescent? (fullRevealPrefix ++ payloadBranchTrace) =
      some MultiPackedState.finalOEP := by
  rfl

theorem detectFirstFinalQuiescent_fallthrough_trace :
    detectFirstFinalQuiescent? (fullRevealPrefix ++ payloadFallthroughTrace) =
      some MultiPackedState.finalOEP := by
  rfl

theorem intermediate_oep_detection_is_not_enough :
    detectFirstFinalQuiescent? firstRevealPrefix = none := by
  exact detectFirstFinalQuiescent_after_first_reveal

theorem final_oep_detection_enables_payload_recovery
    {trace : Trace MultiPackedVisible} :
    detectFirstFinalQuiescent? (fullRevealPrefix ++ trace) = some MultiPackedState.finalOEP ->
    graphAcceptsTrace multiPackedHostGraph MultiPackedState.stubEntry (fullRevealPrefix ++ trace) ->
    graphAcceptsTrace finalPayloadGraph FinalPayloadState.entry (eraseRevealTrace trace) := by
  intro hdetect htrace
  have hq : imageStageOf MultiPackedState.finalOEP = MultiImageStage.quiescent := by
    simpa using
      detectFirstFinalQuiescent_sound
        (trace := fullRevealPrefix ++ trace)
        (q := MultiPackedState.finalOEP)
        hdetect
  cases hq
  exact multistage_recoverability_after_full_reveal htrace

end ObfuscationMath.Applied.Packing.MultiStageUnpackerDetection
