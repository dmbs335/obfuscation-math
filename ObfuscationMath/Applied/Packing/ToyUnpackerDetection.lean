import ObfuscationMath.Applied.Packing.ToyUnpacker

namespace ObfuscationMath.Applied.Packing.ToyUnpackerDetection

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Applied.Packing.ToyUnpacker

def stepPacked? : PackedState -> PackedVisible -> Option PackedState
  | PackedState.stubEntry, PackedVisible.writePayload => some PackedState.stubWritten
  | PackedState.stubWritten, PackedVisible.resolveImports => some PackedState.stubResolved
  | PackedState.stubResolved, PackedVisible.jumpOEP => some PackedState.oep
  | PackedState.oep, PackedVisible.branch => some PackedState.payloadBranch
  | PackedState.oep, PackedVisible.ret => some PackedState.halt
  | PackedState.payloadBranch, PackedVisible.ret => some PackedState.halt
  | _, _ => none

def runPackedTrace? : PackedState -> Trace PackedVisible -> Option PackedState
  | s, [] => some s
  | s, act :: rest =>
      match stepPacked? s act with
      | none => none
      | some s' => runPackedTrace? s' rest

def firstQuiescentState? : PackedState -> Trace PackedVisible -> Option PackedState
  | s, trace =>
      if imageStageOf s = ImageStage.quiescent then
        some s
      else
        match trace with
        | [] => none
        | act :: rest =>
            match stepPacked? s act with
            | none => none
            | some s' => firstQuiescentState? s' rest

def detectFirstQuiescent? : Trace PackedVisible -> Option PackedState :=
  firstQuiescentState? PackedState.stubEntry

theorem stepPacked_sound
    {src : PackedState} {act : PackedVisible} {dst : PackedState} :
    stepPacked? src act = some dst ->
    observableGraphHasEdge packedHostGraph src act dst := by
  intro h
  rw [observableGraphHasEdge, packedHostGraph]
  cases src <;> cases act <;> cases dst <;> simp [stepPacked?] at h
  · exact List.mem_cons_self _ _
  · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))

theorem runPackedTrace_sound
    {src : PackedState} {trace : Trace PackedVisible} {dst : PackedState} :
    runPackedTrace? src trace = some dst ->
    graphTrace packedHostGraph src trace dst := by
  induction trace generalizing src dst with
  | nil =>
      intro h
      simpa [runPackedTrace?, graphTrace] using h
  | cons act rest ih =>
      intro h
      cases hstep : stepPacked? src act with
      | none =>
          simp [runPackedTrace?, hstep] at h
      | some mid =>
          have hrest : runPackedTrace? mid rest = some dst := by
            simpa [runPackedTrace?, hstep] using h
          have hedge : observableGraphHasEdge packedHostGraph src act mid :=
            stepPacked_sound hstep
          exact ⟨mid, hedge, ih hrest⟩

theorem firstQuiescentState_sound
    {src : PackedState} {trace : Trace PackedVisible} {q : PackedState} :
    firstQuiescentState? src trace = some q ->
    imageStageOf q = ImageStage.quiescent := by
  induction trace generalizing src q with
  | nil =>
      by_cases hstage : imageStageOf src = ImageStage.quiescent
      · simp [firstQuiescentState?, hstage]
        intro hq
        cases hq
        exact hstage
      · simp [firstQuiescentState?, hstage]
  | cons act rest ih =>
      by_cases hstage : imageStageOf src = ImageStage.quiescent
      · simp [firstQuiescentState?, hstage]
        intro hq
        cases hq
        exact hstage
      · cases hstep : stepPacked? src act with
        | none =>
            simp [firstQuiescentState?, hstage, hstep]
        | some next =>
            simp [firstQuiescentState?, hstage, hstep]
            intro h
            exact ih h

theorem detectFirstQuiescent_sound
    {trace : Trace PackedVisible} {q : PackedState} :
    detectFirstQuiescent? trace = some q ->
    imageStageOf q = ImageStage.quiescent := by
  exact firstQuiescentState_sound (src := PackedState.stubEntry)

theorem runPackedTrace_nil :
    runPackedTrace? PackedState.stubEntry [] = some PackedState.stubEntry := by
  rfl

theorem runPackedTrace_after_write :
    runPackedTrace? PackedState.stubEntry [PackedVisible.writePayload] =
      some PackedState.stubWritten := by
  rfl

theorem runPackedTrace_after_resolve :
    runPackedTrace? PackedState.stubEntry
      [PackedVisible.writePayload, PackedVisible.resolveImports] =
      some PackedState.stubResolved := by
  rfl

theorem runPackedTrace_at_oep :
    runPackedTrace? PackedState.stubEntry unpackingPrefix = some PackedState.oep := by
  rfl

theorem detectFirstQuiescent_nil :
    detectFirstQuiescent? [] = none := by
  rfl

theorem detectFirstQuiescent_after_write :
    detectFirstQuiescent? [PackedVisible.writePayload] = none := by
  rfl

theorem detectFirstQuiescent_after_resolve :
    detectFirstQuiescent? [PackedVisible.writePayload, PackedVisible.resolveImports] = none := by
  rfl

theorem detectFirstQuiescent_at_oep :
    detectFirstQuiescent? unpackingPrefix = some PackedState.oep := by
  rfl

theorem detectFirstQuiescent_branch_trace :
    detectFirstQuiescent? (unpackingPrefix ++ payloadBranchTrace) = some PackedState.oep := by
  rfl

theorem detectFirstQuiescent_fallthrough_trace :
    detectFirstQuiescent? (unpackingPrefix ++ payloadFallthroughTrace) = some PackedState.oep := by
  rfl

theorem oep_detection_enables_payload_recovery
    {trace : Trace PackedVisible} :
    detectFirstQuiescent? (unpackingPrefix ++ trace) = some PackedState.oep ->
    graphAcceptsTrace packedHostGraph PackedState.stubEntry (unpackingPrefix ++ trace) ->
    graphAcceptsTrace payloadGraph PayloadState.entry (eraseUnpackingTrace trace) := by
  intro hdetect htrace
  have hq : imageStageOf PackedState.oep = ImageStage.quiescent := by
    simpa using
      detectFirstQuiescent_sound
        (trace := unpackingPrefix ++ trace)
        (q := PackedState.oep)
        hdetect
  cases hq
  exact stagewise_recoverability_after_unpacking htrace

end ObfuscationMath.Applied.Packing.ToyUnpackerDetection
