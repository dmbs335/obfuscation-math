import ObfuscationMath.Examples.MultiStageModuleBackedCompositionToy

namespace ObfuscationMath.Examples.MultiStageModuleBackedDetectionToy

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Theorems.CompositionRecoverability
open ObfuscationMath.Applied.VM.DispatcherPracticalQuotient
open ObfuscationMath.Applied.VM.DispatcherSemanticProjection
open ObfuscationMath.Applied.VM.WeakDispatcherQuotient
open ObfuscationMath.Examples.ModuleBackedCompositionToy
open ObfuscationMath.Examples.MultiStageModuleBackedCompositionToy

inductive ProtectedDumpStage where
  | packed
  | intermediate
  | quiescent
deriving DecidableEq, Repr

def protectedImageStageOf : MultiStageProtectedVMState -> ProtectedDumpStage
  | MultiStageProtectedVMState.zeroStubEntry => ProtectedDumpStage.packed
  | MultiStageProtectedVMState.zeroStubWritten => ProtectedDumpStage.packed
  | MultiStageProtectedVMState.nonzeroStubEntry => ProtectedDumpStage.packed
  | MultiStageProtectedVMState.nonzeroStubWritten => ProtectedDumpStage.packed
  | MultiStageProtectedVMState.zeroStage1OEP => ProtectedDumpStage.intermediate
  | MultiStageProtectedVMState.zeroStage2Decoded => ProtectedDumpStage.intermediate
  | MultiStageProtectedVMState.nonzeroStage1OEP => ProtectedDumpStage.intermediate
  | MultiStageProtectedVMState.nonzeroStage2Decoded => ProtectedDumpStage.intermediate
  | MultiStageProtectedVMState.final _ => ProtectedDumpStage.quiescent

def stepVM? : VMState -> VMVisible -> Option VMState
  | VMState.entryZeroClean, VMVisible.loadHandler => some VMState.pushZeroHandler
  | VMState.entryZeroDirty, VMVisible.loadHandler => some VMState.pushZeroHandler
  | VMState.entryNonzeroClean, VMVisible.loadHandler => some VMState.pushNonzeroHandler
  | VMState.entryNonzeroDirty, VMVisible.loadHandler => some VMState.pushNonzeroHandler
  | VMState.pushZeroHandler, VMVisible.pushLit => some VMState.branchZeroDispatch
  | VMState.pushNonzeroHandler, VMVisible.pushLit => some VMState.branchNonzeroDispatch
  | VMState.branchZeroDispatch, VMVisible.dispatch => some VMState.jumpZeroHandler
  | VMState.branchNonzeroDispatch, VMVisible.dispatch => some VMState.addHandler
  | VMState.jumpZeroHandler, VMVisible.jumpZero => some VMState.halt
  | VMState.addHandler, VMVisible.add => some VMState.halt
  | _, _ => none

def stepProtected? : ProtectedVMState -> ProtectedVMVisible -> Option ProtectedVMState
  | ProtectedVMState.zeroStubEntry, ProtectedVMVisible.writePayload =>
      some ProtectedVMState.zeroStubWritten
  | ProtectedVMState.zeroStubWritten, ProtectedVMVisible.resolveImports =>
      some ProtectedVMState.zeroStubResolved
  | ProtectedVMState.zeroStubResolved, ProtectedVMVisible.jumpOEP =>
      some (ProtectedVMState.vm VMState.entryZeroClean)
  | ProtectedVMState.nonzeroStubEntry, ProtectedVMVisible.writePayload =>
      some ProtectedVMState.nonzeroStubWritten
  | ProtectedVMState.nonzeroStubWritten, ProtectedVMVisible.resolveImports =>
      some ProtectedVMState.nonzeroStubResolved
  | ProtectedVMState.nonzeroStubResolved, ProtectedVMVisible.jumpOEP =>
      some (ProtectedVMState.vm VMState.entryNonzeroClean)
  | ProtectedVMState.vm s, ProtectedVMVisible.loadHandler =>
      Option.map ProtectedVMState.vm (stepVM? s VMVisible.loadHandler)
  | ProtectedVMState.vm s, ProtectedVMVisible.pushLit =>
      Option.map ProtectedVMState.vm (stepVM? s VMVisible.pushLit)
  | ProtectedVMState.vm s, ProtectedVMVisible.dispatch =>
      Option.map ProtectedVMState.vm (stepVM? s VMVisible.dispatch)
  | ProtectedVMState.vm s, ProtectedVMVisible.jumpZero =>
      Option.map ProtectedVMState.vm (stepVM? s VMVisible.jumpZero)
  | ProtectedVMState.vm s, ProtectedVMVisible.add =>
      Option.map ProtectedVMState.vm (stepVM? s VMVisible.add)
  | _, _ => none

def stepMultiStageProtected? :
    MultiStageProtectedVMState ->
      MultiStageProtectedVMVisible -> Option MultiStageProtectedVMState
  | MultiStageProtectedVMState.zeroStubEntry, MultiStageProtectedVMVisible.writeStage1 =>
      some MultiStageProtectedVMState.zeroStubWritten
  | MultiStageProtectedVMState.zeroStubWritten, MultiStageProtectedVMVisible.jumpStage1 =>
      some MultiStageProtectedVMState.zeroStage1OEP
  | MultiStageProtectedVMState.zeroStage1OEP, MultiStageProtectedVMVisible.decryptStage2 =>
      some MultiStageProtectedVMState.zeroStage2Decoded
  | MultiStageProtectedVMState.zeroStage2Decoded, MultiStageProtectedVMVisible.jumpFinal =>
      some (MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry)
  | MultiStageProtectedVMState.nonzeroStubEntry, MultiStageProtectedVMVisible.writeStage1 =>
      some MultiStageProtectedVMState.nonzeroStubWritten
  | MultiStageProtectedVMState.nonzeroStubWritten, MultiStageProtectedVMVisible.jumpStage1 =>
      some MultiStageProtectedVMState.nonzeroStage1OEP
  | MultiStageProtectedVMState.nonzeroStage1OEP, MultiStageProtectedVMVisible.decryptStage2 =>
      some MultiStageProtectedVMState.nonzeroStage2Decoded
  | MultiStageProtectedVMState.nonzeroStage2Decoded, MultiStageProtectedVMVisible.jumpFinal =>
      some (MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry)
  | MultiStageProtectedVMState.final s, MultiStageProtectedVMVisible.packed act =>
      Option.map MultiStageProtectedVMState.final (stepProtected? s act)
  | _, _ => none

def runMultiStageProtectedTrace? :
    MultiStageProtectedVMState ->
      Trace MultiStageProtectedVMVisible -> Option MultiStageProtectedVMState
  | s, [] => some s
  | s, act :: rest =>
      match stepMultiStageProtected? s act with
      | none => none
      | some s' => runMultiStageProtectedTrace? s' rest

def firstFinalProtectedState? :
    MultiStageProtectedVMState ->
      Trace MultiStageProtectedVMVisible -> Option MultiStageProtectedVMState
  | s, trace =>
      if protectedImageStageOf s = ProtectedDumpStage.quiescent then
        some s
      else
        match trace with
        | [] => none
        | act :: rest =>
            match stepMultiStageProtected? s act with
            | none => none
            | some s' => firstFinalProtectedState? s' rest

def detectZeroFirstFinalProtected? :
    Trace MultiStageProtectedVMVisible -> Option MultiStageProtectedVMState :=
  firstFinalProtectedState? MultiStageProtectedVMState.zeroStubEntry

def detectNonzeroFirstFinalProtected? :
    Trace MultiStageProtectedVMVisible -> Option MultiStageProtectedVMState :=
  firstFinalProtectedState? MultiStageProtectedVMState.nonzeroStubEntry

def protectedRevealFreeTrace : Trace MultiStageProtectedVMVisible -> Prop
  | [] => True
  | act :: rest =>
      match eraseMultiStagePackingNoise act with
      | none => False
      | some _ => protectedRevealFreeTrace rest

def protectedRevealStableFrom (src : MultiStageProtectedVMState) : Prop :=
  ∀ {trace : Trace MultiStageProtectedVMVisible},
    graphAcceptsTrace multiStageProtectedVMGraph src trace ->
    protectedRevealFreeTrace trace

def certifiedProtectedDumpPoint (src : MultiStageProtectedVMState) : Prop :=
  protectedImageStageOf src = ProtectedDumpStage.quiescent ∧ protectedRevealStableFrom src

theorem stepVM_sound
    {src : VMState} {act : VMVisible} {dst : VMState} :
    stepVM? src act = some dst ->
    observableGraphHasEdge vmGraph src act dst := by
  intro h
  rw [observableGraphHasEdge, vmGraph]
  cases src <;> cases act <;> cases dst <;> simp [stepVM?] at h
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
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))))))

theorem stepProtected_sound
    {src : ProtectedVMState} {act : ProtectedVMVisible} {dst : ProtectedVMState} :
    stepProtected? src act = some dst ->
    observableGraphHasEdge protectedVMGraph src act dst := by
  intro h
  rw [observableGraphHasEdge, protectedVMGraph]
  cases src <;> cases act <;> cases dst <;> simp [stepProtected?] at h
  · apply List.mem_append.mpr
    left
    cases h
    exact List.mem_cons_self _ _
  · apply List.mem_append.mpr
    left
    cases h
    exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
  · apply List.mem_append.mpr
    left
    cases h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
  · apply List.mem_append.mpr
    left
    cases h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
  · apply List.mem_append.mpr
    left
    cases h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
  · apply List.mem_append.mpr
    left
    cases h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
  · simpa [observableGraphHasEdge, protectedVMGraph] using
      (liftedVmEdge_mem (stepVM_sound h))
  · simpa [observableGraphHasEdge, protectedVMGraph] using
      (liftedVmEdge_mem (stepVM_sound h))
  · simpa [observableGraphHasEdge, protectedVMGraph] using
      (liftedVmEdge_mem (stepVM_sound h))
  · simpa [observableGraphHasEdge, protectedVMGraph] using
      (liftedVmEdge_mem (stepVM_sound h))
  · simpa [observableGraphHasEdge, protectedVMGraph] using
      (liftedVmEdge_mem (stepVM_sound h))

theorem stepMultiStageProtected_sound
    {src : MultiStageProtectedVMState}
    {act : MultiStageProtectedVMVisible}
    {dst : MultiStageProtectedVMState} :
    stepMultiStageProtected? src act = some dst ->
    observableGraphHasEdge multiStageProtectedVMGraph src act dst := by
  intro h
  cases src with
  | zeroStubEntry =>
      cases act with
      | writeStage1 =>
          cases dst with
          | zeroStubWritten =>
              rw [observableGraphHasEdge, multiStageProtectedVMGraph]
              apply List.mem_append.mpr
              left
              exact List.mem_cons_self _ _
          | _ =>
              simp [stepMultiStageProtected?] at h
      | _ =>
          simp [stepMultiStageProtected?] at h
  | zeroStubWritten =>
      cases act with
      | jumpStage1 =>
          cases dst with
          | zeroStage1OEP =>
              rw [observableGraphHasEdge, multiStageProtectedVMGraph]
              apply List.mem_append.mpr
              left
              exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
          | _ =>
              simp [stepMultiStageProtected?] at h
      | _ =>
          simp [stepMultiStageProtected?] at h
  | zeroStage1OEP =>
      cases act with
      | decryptStage2 =>
          cases dst with
          | zeroStage2Decoded =>
              rw [observableGraphHasEdge, multiStageProtectedVMGraph]
              apply List.mem_append.mpr
              left
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
          | _ =>
              simp [stepMultiStageProtected?] at h
      | _ =>
          simp [stepMultiStageProtected?] at h
  | zeroStage2Decoded =>
      cases act with
      | jumpFinal =>
          cases dst with
          | final s =>
              have hs : ProtectedVMState.zeroStubEntry = s := by
                simpa [stepMultiStageProtected?] using h
              rw [observableGraphHasEdge, multiStageProtectedVMGraph]
              apply List.mem_append.mpr
              left
              cases hs
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
          | _ =>
              simp [stepMultiStageProtected?] at h
      | _ =>
          simp [stepMultiStageProtected?] at h
  | nonzeroStubEntry =>
      cases act with
      | writeStage1 =>
          cases dst with
          | nonzeroStubWritten =>
              rw [observableGraphHasEdge, multiStageProtectedVMGraph]
              apply List.mem_append.mpr
              left
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
          | _ =>
              simp [stepMultiStageProtected?] at h
      | _ =>
          simp [stepMultiStageProtected?] at h
  | nonzeroStubWritten =>
      cases act with
      | jumpStage1 =>
          cases dst with
          | nonzeroStage1OEP =>
              rw [observableGraphHasEdge, multiStageProtectedVMGraph]
              apply List.mem_append.mpr
              left
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
          | _ =>
              simp [stepMultiStageProtected?] at h
      | _ =>
          simp [stepMultiStageProtected?] at h
  | nonzeroStage1OEP =>
      cases act with
      | decryptStage2 =>
          cases dst with
          | nonzeroStage2Decoded =>
              rw [observableGraphHasEdge, multiStageProtectedVMGraph]
              apply List.mem_append.mpr
              left
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))
          | _ =>
              simp [stepMultiStageProtected?] at h
      | _ =>
          simp [stepMultiStageProtected?] at h
  | nonzeroStage2Decoded =>
      cases act with
      | jumpFinal =>
          cases dst with
          | final s =>
              have hs : ProtectedVMState.nonzeroStubEntry = s := by
                simpa [stepMultiStageProtected?] using h
              rw [observableGraphHasEdge, multiStageProtectedVMGraph]
              apply List.mem_append.mpr
              left
              cases hs
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))))
          | _ =>
              simp [stepMultiStageProtected?] at h
      | _ =>
          simp [stepMultiStageProtected?] at h
  | final s =>
      cases act with
      | writeStage1 =>
          cases dst <;> simp [stepMultiStageProtected?] at h
      | jumpStage1 =>
          cases dst <;> simp [stepMultiStageProtected?] at h
      | decryptStage2 =>
          cases dst <;> simp [stepMultiStageProtected?] at h
      | jumpFinal =>
          cases dst <;> simp [stepMultiStageProtected?] at h
      | packed pact =>
          cases dst with
          | zeroStubEntry => simp [stepMultiStageProtected?] at h
          | zeroStubWritten => simp [stepMultiStageProtected?] at h
          | zeroStage1OEP => simp [stepMultiStageProtected?] at h
          | zeroStage2Decoded => simp [stepMultiStageProtected?] at h
          | nonzeroStubEntry => simp [stepMultiStageProtected?] at h
          | nonzeroStubWritten => simp [stepMultiStageProtected?] at h
          | nonzeroStage1OEP => simp [stepMultiStageProtected?] at h
          | nonzeroStage2Decoded => simp [stepMultiStageProtected?] at h
          | final dst' =>
              have hstep : stepProtected? s pact = some dst' := by
                simpa [stepMultiStageProtected?] using h
              have hprot : observableGraphHasEdge protectedVMGraph s pact dst' :=
                stepProtected_sound hstep
              simpa [observableGraphHasEdge, multiStageProtectedVMGraph, liftProtectedVisible] using
                (liftedProtectedEdge_mem hprot)

theorem runMultiStageProtectedTrace_sound
    {src : MultiStageProtectedVMState}
    {trace : Trace MultiStageProtectedVMVisible}
    {dst : MultiStageProtectedVMState} :
    runMultiStageProtectedTrace? src trace = some dst ->
    graphTrace multiStageProtectedVMGraph src trace dst := by
  induction trace generalizing src dst with
  | nil =>
      intro h
      simpa [runMultiStageProtectedTrace?, graphTrace] using h
  | cons act rest ih =>
      intro h
      cases hstep : stepMultiStageProtected? src act with
      | none =>
          simp [runMultiStageProtectedTrace?, hstep] at h
      | some mid =>
          have hrest : runMultiStageProtectedTrace? mid rest = some dst := by
            simpa [runMultiStageProtectedTrace?, hstep] using h
          exact ⟨mid, stepMultiStageProtected_sound hstep, ih hrest⟩

theorem firstFinalProtectedState_sound
    {src : MultiStageProtectedVMState}
    {trace : Trace MultiStageProtectedVMVisible}
    {q : MultiStageProtectedVMState} :
    firstFinalProtectedState? src trace = some q ->
    protectedImageStageOf q = ProtectedDumpStage.quiescent := by
  induction trace generalizing src q with
  | nil =>
      by_cases hstage : protectedImageStageOf src = ProtectedDumpStage.quiescent
      · simp [firstFinalProtectedState?, hstage]
        intro hq
        cases hq
        exact hstage
      · simp [firstFinalProtectedState?, hstage]
  | cons act rest ih =>
      by_cases hstage : protectedImageStageOf src = ProtectedDumpStage.quiescent
      · simp [firstFinalProtectedState?, hstage]
        intro hq
        cases hq
        exact hstage
      · cases hstep : stepMultiStageProtected? src act with
        | none =>
            simp [firstFinalProtectedState?, hstage, hstep]
        | some next =>
            simp [firstFinalProtectedState?, hstage, hstep]
            intro h
            exact ih h

theorem quiescent_final_edge_preserves_reveal_stability
    {src : MultiStageProtectedVMState}
    {act : MultiStageProtectedVMVisible}
    {dst : MultiStageProtectedVMState} :
    observableGraphHasEdge multiStageProtectedVMGraph src act dst ->
    protectedImageStageOf src = ProtectedDumpStage.quiescent ->
    protectedImageStageOf dst = ProtectedDumpStage.quiescent /\
      eraseMultiStagePackingNoise act ≠ none := by
  intro hedge hsrc
  cases src with
  | zeroStubEntry => cases hsrc
  | zeroStubWritten => cases hsrc
  | zeroStage1OEP => cases hsrc
  | zeroStage2Decoded => cases hsrc
  | nonzeroStubEntry => cases hsrc
  | nonzeroStubWritten => cases hsrc
  | nonzeroStage1OEP => cases hsrc
  | nonzeroStage2Decoded => cases hsrc
  | final s =>
      rw [observableGraphHasEdge, multiStageProtectedVMGraph] at hedge
      rcases List.mem_append.mp hedge with hprefix | hgraph
      · rw [multiStageProtectedPrefixEdges] at hprefix
        repeat
          (rcases List.mem_cons.mp hprefix with h | hprefix
           · cases h)
        cases hprefix
      · rcases List.mem_map.mp hgraph with ⟨edge, _, hpair⟩
        rcases edge with ⟨src', edge'⟩
        rcases edge' with ⟨act', dst'⟩
        cases hpair
        constructor <;> simp [protectedImageStageOf, eraseMultiStagePackingNoise, liftProtectedVisible]

theorem quiescent_graphTrace_is_reveal_free
    {src : MultiStageProtectedVMState}
    {trace : Trace MultiStageProtectedVMVisible}
    {dst : MultiStageProtectedVMState} :
    protectedImageStageOf src = ProtectedDumpStage.quiescent ->
    graphTrace multiStageProtectedVMGraph src trace dst ->
    protectedRevealFreeTrace trace := by
  induction trace generalizing src dst with
  | nil =>
      intro _ _
      trivial
  | cons act rest ih =>
      intro hsrc htrace
      rcases htrace with ⟨mid, hedge, hrest⟩
      rcases quiescent_final_edge_preserves_reveal_stability hedge hsrc with ⟨hmid, hpacked⟩
      cases hnoise : eraseMultiStagePackingNoise act with
      | none =>
          contradiction
      | some packedAct =>
          simpa [protectedRevealFreeTrace, hnoise] using ih hmid hrest

theorem quiescent_states_are_certified
    {src : MultiStageProtectedVMState} :
    protectedImageStageOf src = ProtectedDumpStage.quiescent ->
    protectedRevealStableFrom src := by
  intro hsrc trace htrace
  rcases htrace with ⟨dst, hgraph⟩
  exact quiescent_graphTrace_is_reveal_free hsrc hgraph

def firstRevealPrefix : Trace MultiStageProtectedVMVisible :=
  [MultiStageProtectedVMVisible.writeStage1, MultiStageProtectedVMVisible.jumpStage1]

def futureZeroRevealTrace : Trace MultiStageProtectedVMVisible :=
  [MultiStageProtectedVMVisible.decryptStage2, MultiStageProtectedVMVisible.jumpFinal] ++
    liftProtectedTrace protectedJumpTrace

theorem zeroStage1OEP_accepts_future_reveal_trace :
    graphAcceptsTrace multiStageProtectedVMGraph
      MultiStageProtectedVMState.zeroStage1OEP futureZeroRevealTrace := by
  exact ⟨MultiStageProtectedVMState.final (ProtectedVMState.vm VMState.halt),
    runMultiStageProtectedTrace_sound (src := MultiStageProtectedVMState.zeroStage1OEP) rfl⟩

theorem future_zero_reveal_trace_is_not_reveal_free :
    ¬ protectedRevealFreeTrace futureZeroRevealTrace := by
  simp [futureZeroRevealTrace, protectedRevealFreeTrace, eraseMultiStagePackingNoise]

theorem zeroStage1OEP_is_not_reveal_stable :
    ¬ protectedRevealStableFrom MultiStageProtectedVMState.zeroStage1OEP := by
  intro hstable
  have htrace :
      protectedRevealFreeTrace futureZeroRevealTrace :=
    hstable zeroStage1OEP_accepts_future_reveal_trace
  exact future_zero_reveal_trace_is_not_reveal_free htrace

theorem zeroStage1OEP_is_not_certified_dump_point :
    ¬ certifiedProtectedDumpPoint MultiStageProtectedVMState.zeroStage1OEP := by
  intro hcert
  exact zeroStage1OEP_is_not_reveal_stable hcert.2

theorem finalZeroEntry_is_certified_dump_point :
    certifiedProtectedDumpPoint
      (MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry) := by
  refine ⟨rfl, ?_⟩
  exact quiescent_states_are_certified
    (src := MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry) rfl

theorem finalNonzeroEntry_is_certified_dump_point :
    certifiedProtectedDumpPoint
      (MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry) := by
  refine ⟨rfl, ?_⟩
  exact quiescent_states_are_certified
    (src := MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry) rfl

theorem detectZero_after_first_reveal :
    detectZeroFirstFinalProtected? firstRevealPrefix = none := by
  rfl

theorem detectZero_at_final_dump :
    detectZeroFirstFinalProtected? fullRevealPrefix =
      some (MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry) := by
  rfl

theorem detectNonzero_at_final_dump :
    detectNonzeroFirstFinalProtected? fullRevealPrefix =
      some (MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry) := by
  rfl

theorem detectZero_jump_trace :
    detectZeroFirstFinalProtected? multiStageProtectedJumpTrace =
      some (MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry) := by
  rfl

theorem detectNonzero_add_trace :
    detectNonzeroFirstFinalProtected? multiStageProtectedAddTrace =
      some (MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry) := by
  rfl

theorem detected_zero_state_is_certified_dump_point
    {trace : Trace MultiStageProtectedVMVisible} :
    detectZeroFirstFinalProtected? trace =
      some (MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry) ->
    certifiedProtectedDumpPoint
      (MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry) := by
  intro hdetect
  have hq :
      protectedImageStageOf (MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry) =
        ProtectedDumpStage.quiescent := by
    simpa using
      firstFinalProtectedState_sound
        (src := MultiStageProtectedVMState.zeroStubEntry)
        (trace := trace)
        (q := MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry)
        hdetect
  cases hq
  exact finalZeroEntry_is_certified_dump_point

theorem detected_nonzero_state_is_certified_dump_point
    {trace : Trace MultiStageProtectedVMVisible} :
    detectNonzeroFirstFinalProtected? trace =
      some (MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry) ->
    certifiedProtectedDumpPoint
      (MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry) := by
  intro hdetect
  have hq :
      protectedImageStageOf (MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry) =
        ProtectedDumpStage.quiescent := by
    simpa using
      firstFinalProtectedState_sound
        (src := MultiStageProtectedVMState.nonzeroStubEntry)
        (trace := trace)
        (q := MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry)
        hdetect
  cases hq
  exact finalNonzeroEntry_is_certified_dump_point

theorem detected_zero_dump_point_enables_semantic_recovery :
    detectZeroFirstFinalProtected? multiStageProtectedJumpTrace =
      some (MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry) ->
    certifiedProtectedDumpPoint
      (MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry) /\
    multiStageModuleBackedProtectedPipeline.targetAccepts semanticJumpTrace := by
  intro hdetect
  constructor
  · exact detected_zero_state_is_certified_dump_point hdetect
  · have hsrc :
        multiStageModuleBackedProtectedPipeline.sourceAccepts multiStageProtectedJumpTrace :=
      Or.inl ⟨rfl, multiStageProtectedVMGraph_accepts_jump_trace⟩
    exact
      (multiStageModuleBackedProtectedPipeline_exact
        (trace := multiStageProtectedJumpTrace) (Or.inl rfl)).1 hsrc

theorem detected_nonzero_dump_point_enables_semantic_recovery :
    detectNonzeroFirstFinalProtected? multiStageProtectedAddTrace =
      some (MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry) ->
    certifiedProtectedDumpPoint
      (MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry) /\
    multiStageModuleBackedProtectedPipeline.targetAccepts semanticAddTrace := by
  intro hdetect
  constructor
  · exact detected_nonzero_state_is_certified_dump_point hdetect
  · have hsrc :
        multiStageModuleBackedProtectedPipeline.sourceAccepts multiStageProtectedAddTrace :=
      Or.inr ⟨rfl, multiStageProtectedVMGraph_accepts_add_trace⟩
    exact
      (multiStageModuleBackedProtectedPipeline_exact
        (trace := multiStageProtectedAddTrace) (Or.inr rfl)).1 hsrc

end ObfuscationMath.Examples.MultiStageModuleBackedDetectionToy
