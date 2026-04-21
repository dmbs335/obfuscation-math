import ObfuscationMath.Examples.ModuleBackedCompositionToy

namespace ObfuscationMath.Examples.MultiStageModuleBackedCompositionToy

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Theorems.CompositionRecoverability
open ObfuscationMath.Examples.ModuleBackedCompositionToy
open ObfuscationMath.Applied.VM.DispatcherSemanticProjection
open ObfuscationMath.Applied.VM.WeakDispatcherQuotient

inductive MultiStageProtectedVMVisible where
  | writeStage1
  | jumpStage1
  | decryptStage2
  | jumpFinal
  | packed (act : ProtectedVMVisible)
deriving DecidableEq, Repr

inductive MultiStageProtectedVMState where
  | zeroStubEntry
  | zeroStubWritten
  | zeroStage1OEP
  | zeroStage2Decoded
  | nonzeroStubEntry
  | nonzeroStubWritten
  | nonzeroStage1OEP
  | nonzeroStage2Decoded
  | final (s : ProtectedVMState)
deriving DecidableEq, Repr

def liftProtectedVisible : ProtectedVMVisible -> MultiStageProtectedVMVisible
  | act => MultiStageProtectedVMVisible.packed act

def liftProtectedTrace : Trace ProtectedVMVisible -> Trace MultiStageProtectedVMVisible
  | [] => []
  | act :: rest => liftProtectedVisible act :: liftProtectedTrace rest

def eraseMultiStagePackingNoise : MultiStageProtectedVMVisible -> Option ProtectedVMVisible
  | MultiStageProtectedVMVisible.writeStage1 => none
  | MultiStageProtectedVMVisible.jumpStage1 => none
  | MultiStageProtectedVMVisible.decryptStage2 => none
  | MultiStageProtectedVMVisible.jumpFinal => none
  | MultiStageProtectedVMVisible.packed act => some act

def eraseMultiStagePackingTrace :
    Trace MultiStageProtectedVMVisible -> Trace ProtectedVMVisible
  | [] => []
  | act :: rest =>
      match eraseMultiStagePackingNoise act with
      | none => eraseMultiStagePackingTrace rest
      | some act' => act' :: eraseMultiStagePackingTrace rest

def fullRevealPrefix : Trace MultiStageProtectedVMVisible :=
  [ MultiStageProtectedVMVisible.writeStage1
  , MultiStageProtectedVMVisible.jumpStage1
  , MultiStageProtectedVMVisible.decryptStage2
  , MultiStageProtectedVMVisible.jumpFinal
  ]

def multiStageProtectedJumpTrace : Trace MultiStageProtectedVMVisible :=
  fullRevealPrefix ++ liftProtectedTrace protectedJumpTrace

def multiStageProtectedAddTrace : Trace MultiStageProtectedVMVisible :=
  fullRevealPrefix ++ liftProtectedTrace protectedAddTrace

def liftProtectedEdge :
    ProtectedVMState × (ProtectedVMVisible × ProtectedVMState) ->
      MultiStageProtectedVMState × (MultiStageProtectedVMVisible × MultiStageProtectedVMState)
  | (src, (act, dst)) =>
      (MultiStageProtectedVMState.final src,
        (liftProtectedVisible act, MultiStageProtectedVMState.final dst))

def multiStageProtectedPrefixEdges :
    ObservableGraph MultiStageProtectedVMState MultiStageProtectedVMVisible :=
  [ (MultiStageProtectedVMState.zeroStubEntry,
      (MultiStageProtectedVMVisible.writeStage1, MultiStageProtectedVMState.zeroStubWritten))
  , (MultiStageProtectedVMState.zeroStubWritten,
      (MultiStageProtectedVMVisible.jumpStage1, MultiStageProtectedVMState.zeroStage1OEP))
  , (MultiStageProtectedVMState.zeroStage1OEP,
      (MultiStageProtectedVMVisible.decryptStage2, MultiStageProtectedVMState.zeroStage2Decoded))
  , (MultiStageProtectedVMState.zeroStage2Decoded,
      (MultiStageProtectedVMVisible.jumpFinal,
        MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry))
  , (MultiStageProtectedVMState.nonzeroStubEntry,
      (MultiStageProtectedVMVisible.writeStage1, MultiStageProtectedVMState.nonzeroStubWritten))
  , (MultiStageProtectedVMState.nonzeroStubWritten,
      (MultiStageProtectedVMVisible.jumpStage1, MultiStageProtectedVMState.nonzeroStage1OEP))
  , (MultiStageProtectedVMState.nonzeroStage1OEP,
      (MultiStageProtectedVMVisible.decryptStage2, MultiStageProtectedVMState.nonzeroStage2Decoded))
  , (MultiStageProtectedVMState.nonzeroStage2Decoded,
      (MultiStageProtectedVMVisible.jumpFinal,
        MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry))
  ]

def multiStageProtectedVMGraph :
    ObservableGraph MultiStageProtectedVMState MultiStageProtectedVMVisible :=
  multiStageProtectedPrefixEdges ++ protectedVMGraph.map liftProtectedEdge

def protectedViewOfState : MultiStageProtectedVMState -> ProtectedVMState
  | MultiStageProtectedVMState.zeroStubEntry => ProtectedVMState.zeroStubEntry
  | MultiStageProtectedVMState.zeroStubWritten => ProtectedVMState.zeroStubEntry
  | MultiStageProtectedVMState.zeroStage1OEP => ProtectedVMState.zeroStubEntry
  | MultiStageProtectedVMState.zeroStage2Decoded => ProtectedVMState.zeroStubEntry
  | MultiStageProtectedVMState.nonzeroStubEntry => ProtectedVMState.nonzeroStubEntry
  | MultiStageProtectedVMState.nonzeroStubWritten => ProtectedVMState.nonzeroStubEntry
  | MultiStageProtectedVMState.nonzeroStage1OEP => ProtectedVMState.nonzeroStubEntry
  | MultiStageProtectedVMState.nonzeroStage2Decoded => ProtectedVMState.nonzeroStubEntry
  | MultiStageProtectedVMState.final s => s

theorem erase_liftProtectedTrace (trace : Trace ProtectedVMVisible) :
    eraseMultiStagePackingTrace (liftProtectedTrace trace) = trace := by
  induction trace with
  | nil =>
      rfl
  | cons act rest ih =>
      simp [liftProtectedTrace, eraseMultiStagePackingTrace, eraseMultiStagePackingNoise,
        liftProtectedVisible, ih]

theorem erase_multiStageProtectedJumpTrace :
    eraseMultiStagePackingTrace multiStageProtectedJumpTrace = protectedJumpTrace := by
  simpa [multiStageProtectedJumpTrace, fullRevealPrefix, eraseMultiStagePackingTrace] using
    erase_liftProtectedTrace protectedJumpTrace

theorem erase_multiStageProtectedAddTrace :
    eraseMultiStagePackingTrace multiStageProtectedAddTrace = protectedAddTrace := by
  simpa [multiStageProtectedAddTrace, fullRevealPrefix, eraseMultiStagePackingTrace] using
    erase_liftProtectedTrace protectedAddTrace

theorem liftedProtectedEdge_mem
    {src : ProtectedVMState} {act : ProtectedVMVisible} {dst : ProtectedVMState} :
    observableGraphHasEdge protectedVMGraph src act dst ->
    observableGraphHasEdge multiStageProtectedVMGraph
      (MultiStageProtectedVMState.final src)
      (liftProtectedVisible act)
      (MultiStageProtectedVMState.final dst) := by
  intro hedge
  rw [observableGraphHasEdge, multiStageProtectedVMGraph]
  apply List.mem_append.mpr
  right
  apply List.mem_map.mpr
  exact ⟨(src, (act, dst)), hedge, rfl⟩

theorem multiStageProtectedEdge_projects_to_protected
    {src : MultiStageProtectedVMState}
    {act : MultiStageProtectedVMVisible}
    {dst : MultiStageProtectedVMState} :
    observableGraphHasEdge multiStageProtectedVMGraph src act dst ->
    match eraseMultiStagePackingNoise act with
    | none => protectedViewOfState src = protectedViewOfState dst
    | some act' =>
        observableGraphHasEdge protectedVMGraph
          (protectedViewOfState src) act' (protectedViewOfState dst) := by
  intro hedge
  rw [observableGraphHasEdge, multiStageProtectedVMGraph] at hedge
  rcases List.mem_append.mp hedge with hprefix | hgraph
  · rw [multiStageProtectedPrefixEdges] at hprefix
    repeat
      (rcases List.mem_cons.mp hprefix with h | hprefix
       · cases h <;> rfl)
    cases hprefix
  · rcases List.mem_map.mp hgraph with ⟨edge, hedge', hpair⟩
    rcases edge with ⟨src', edge'⟩
    rcases edge' with ⟨act', dst'⟩
    cases hpair
    simpa [protectedViewOfState, eraseMultiStagePackingNoise, liftProtectedVisible,
      observableGraphHasEdge] using hedge'

theorem multiStageProtectedTrace_projects_to_protected
    {src : MultiStageProtectedVMState}
    {trace : Trace MultiStageProtectedVMVisible}
    {dst : MultiStageProtectedVMState} :
    graphTrace multiStageProtectedVMGraph src trace dst ->
    graphTrace protectedVMGraph
      (protectedViewOfState src)
      (eraseMultiStagePackingTrace trace)
      (protectedViewOfState dst) := by
  induction trace generalizing src dst with
  | nil =>
      intro htrace
      simpa [graphTrace, eraseMultiStagePackingTrace] using congrArg protectedViewOfState htrace
  | cons act rest ih =>
      intro htrace
      rcases htrace with ⟨mid, hedge, hrest⟩
      have hproj := multiStageProtectedEdge_projects_to_protected hedge
      cases hnoise : eraseMultiStagePackingNoise act with
      | none =>
          have hsame : protectedViewOfState src = protectedViewOfState mid := by
            simpa [hnoise] using hproj
          have hrest' := ih hrest
          simpa [graphTrace, eraseMultiStagePackingTrace, hnoise, hsame] using hrest'
      | some act' =>
          have hedge' :
              observableGraphHasEdge protectedVMGraph
                (protectedViewOfState src) act' (protectedViewOfState mid) := by
            simpa [hnoise] using hproj
          have hrest' := ih hrest
          have hstep :
              Exists fun next =>
                observableGraphHasEdge protectedVMGraph
                  (protectedViewOfState src) act' next /\
                graphTrace protectedVMGraph next
                  (eraseMultiStagePackingTrace rest) (protectedViewOfState dst) :=
            ⟨protectedViewOfState mid, hedge', hrest'⟩
          simpa [graphTrace, eraseMultiStagePackingTrace, hnoise] using hstep

theorem multiStageProtectedAcceptsTrace_projects_to_protected
    {src : MultiStageProtectedVMState} {trace : Trace MultiStageProtectedVMVisible} :
    graphAcceptsTrace multiStageProtectedVMGraph src trace ->
    graphAcceptsTrace protectedVMGraph
      (protectedViewOfState src) (eraseMultiStagePackingTrace trace) := by
  intro htrace
  rcases htrace with ⟨dst, hgraph⟩
  exact ⟨protectedViewOfState dst, multiStageProtectedTrace_projects_to_protected hgraph⟩

theorem liftedProtectedGraphTrace
    {src : ProtectedVMState} {trace : Trace ProtectedVMVisible} {dst : ProtectedVMState} :
    graphTrace protectedVMGraph src trace dst ->
    graphTrace multiStageProtectedVMGraph
      (MultiStageProtectedVMState.final src)
      (liftProtectedTrace trace)
      (MultiStageProtectedVMState.final dst) := by
  induction trace generalizing src dst with
  | nil =>
      intro htrace
      simpa [graphTrace, liftProtectedTrace] using congrArg MultiStageProtectedVMState.final htrace
  | cons act rest ih =>
      intro htrace
      rcases htrace with ⟨mid, hedge, hrest⟩
      exact ⟨MultiStageProtectedVMState.final mid, liftedProtectedEdge_mem hedge, ih hrest⟩

theorem liftedProtectedGraphAccepts
    {src : ProtectedVMState} {trace : Trace ProtectedVMVisible} :
    graphAcceptsTrace protectedVMGraph src trace ->
    graphAcceptsTrace multiStageProtectedVMGraph
      (MultiStageProtectedVMState.final src) (liftProtectedTrace trace) := by
  intro htrace
  rcases htrace with ⟨dst, hgraph⟩
  exact ⟨MultiStageProtectedVMState.final dst, liftedProtectedGraphTrace hgraph⟩

theorem zeroFullRevealPrefix_reaches_finalProtectedEntry :
    graphTrace multiStageProtectedVMGraph
      MultiStageProtectedVMState.zeroStubEntry
      fullRevealPrefix
      (MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry) := by
  refine ⟨MultiStageProtectedVMState.zeroStubWritten, ?_, ?_⟩
  · rw [observableGraphHasEdge, multiStageProtectedVMGraph]
    apply List.mem_append.mpr
    left
    exact List.mem_cons_self _ _
  · refine ⟨MultiStageProtectedVMState.zeroStage1OEP, ?_, ?_⟩
    · rw [observableGraphHasEdge, multiStageProtectedVMGraph]
      apply List.mem_append.mpr
      left
      exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    · refine ⟨MultiStageProtectedVMState.zeroStage2Decoded, ?_, ?_⟩
      · rw [observableGraphHasEdge, multiStageProtectedVMGraph]
        apply List.mem_append.mpr
        left
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      · refine ⟨MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry, ?_, rfl⟩
        rw [observableGraphHasEdge, multiStageProtectedVMGraph]
        apply List.mem_append.mpr
        left
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))

theorem nonzeroFullRevealPrefix_reaches_finalProtectedEntry :
    graphTrace multiStageProtectedVMGraph
      MultiStageProtectedVMState.nonzeroStubEntry
      fullRevealPrefix
      (MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry) := by
  refine ⟨MultiStageProtectedVMState.nonzeroStubWritten, ?_, ?_⟩
  · rw [observableGraphHasEdge, multiStageProtectedVMGraph]
    apply List.mem_append.mpr
    left
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
  · refine ⟨MultiStageProtectedVMState.nonzeroStage1OEP, ?_, ?_⟩
    · rw [observableGraphHasEdge, multiStageProtectedVMGraph]
      apply List.mem_append.mpr
      left
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_self _ _)))))
    · refine ⟨MultiStageProtectedVMState.nonzeroStage2Decoded, ?_, ?_⟩
      · rw [observableGraphHasEdge, multiStageProtectedVMGraph]
        apply List.mem_append.mpr
        left
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))
      · refine ⟨MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry, ?_, rfl⟩
        rw [observableGraphHasEdge, multiStageProtectedVMGraph]
        apply List.mem_append.mpr
        left
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))))

theorem multiStageProtectedVMGraph_accepts_jump_trace :
    graphAcceptsTrace multiStageProtectedVMGraph
      MultiStageProtectedVMState.zeroStubEntry
      multiStageProtectedJumpTrace := by
  have hprefix := zeroFullRevealPrefix_reaches_finalProtectedEntry
  have hprotected :
      graphAcceptsTrace multiStageProtectedVMGraph
        (MultiStageProtectedVMState.final ProtectedVMState.zeroStubEntry)
        (liftProtectedTrace protectedJumpTrace) :=
    liftedProtectedGraphAccepts protectedVMGraph_accepts_jump_trace
  rcases hprotected with ⟨dst, htrace⟩
  exact ⟨dst, by
    simpa [multiStageProtectedJumpTrace] using graphTrace_append hprefix htrace⟩

theorem multiStageProtectedVMGraph_accepts_add_trace :
    graphAcceptsTrace multiStageProtectedVMGraph
      MultiStageProtectedVMState.nonzeroStubEntry
      multiStageProtectedAddTrace := by
  have hprefix := nonzeroFullRevealPrefix_reaches_finalProtectedEntry
  have hprotected :
      graphAcceptsTrace multiStageProtectedVMGraph
        (MultiStageProtectedVMState.final ProtectedVMState.nonzeroStubEntry)
        (liftProtectedTrace protectedAddTrace) :=
    liftedProtectedGraphAccepts protectedVMGraph_accepts_add_trace
  rcases hprotected with ⟨dst, htrace⟩
  exact ⟨dst, by
    simpa [multiStageProtectedAddTrace] using graphTrace_append hprefix htrace⟩

theorem multiStageProtected_jump_trace_exact :
    graphAcceptsTrace multiStageProtectedVMGraph
      MultiStageProtectedVMState.zeroStubEntry
      multiStageProtectedJumpTrace <->
      graphAcceptsTrace protectedVMGraph
        ProtectedVMState.zeroStubEntry protectedJumpTrace := by
  constructor
  · intro htrace
    simpa [erase_multiStageProtectedJumpTrace] using
      multiStageProtectedAcceptsTrace_projects_to_protected
        (src := MultiStageProtectedVMState.zeroStubEntry)
        (trace := multiStageProtectedJumpTrace)
        htrace
  · intro _
    exact multiStageProtectedVMGraph_accepts_jump_trace

theorem multiStageProtected_add_trace_exact :
    graphAcceptsTrace multiStageProtectedVMGraph
      MultiStageProtectedVMState.nonzeroStubEntry
      multiStageProtectedAddTrace <->
      graphAcceptsTrace protectedVMGraph
        ProtectedVMState.nonzeroStubEntry protectedAddTrace := by
  constructor
  · intro htrace
    simpa [erase_multiStageProtectedAddTrace] using
      multiStageProtectedAcceptsTrace_projects_to_protected
        (src := MultiStageProtectedVMState.nonzeroStubEntry)
        (trace := multiStageProtectedAddTrace)
        htrace
  · intro _
    exact multiStageProtectedVMGraph_accepts_add_trace

def multiStageProtectedAdmissible (trace : Trace MultiStageProtectedVMVisible) : Prop :=
  trace = multiStageProtectedJumpTrace \/ trace = multiStageProtectedAddTrace

def multiStageProtectedAccepts : Trace MultiStageProtectedVMVisible -> Prop
  | trace =>
      (trace = multiStageProtectedJumpTrace /\
        graphAcceptsTrace multiStageProtectedVMGraph
          MultiStageProtectedVMState.zeroStubEntry trace) \/
      (trace = multiStageProtectedAddTrace /\
        graphAcceptsTrace multiStageProtectedVMGraph
          MultiStageProtectedVMState.nonzeroStubEntry trace)

def multiStagePackingToProtectedStage :
    TraceRecoveryStage MultiStageProtectedVMVisible ProtectedVMVisible where
  admissible := multiStageProtectedAdmissible
  sourceAccepts := multiStageProtectedAccepts
  targetAccepts := protectedVmAccepts
  traceMap := eraseMultiStagePackingTrace
  sound := by
    intro trace hadm hsrc
    cases hadm with
    | inl hjump =>
        subst hjump
        rcases hsrc with h | h
        · exact Or.inl ⟨rfl, multiStageProtected_jump_trace_exact.mp h.2⟩
        · cases h.1
    | inr hadd =>
        subst hadd
        rcases hsrc with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, multiStageProtected_add_trace_exact.mp h.2⟩

def multiStageModuleCompatibility :
    StageCompatibility multiStagePackingToProtectedStage moduleBackedProtectedPipeline where
  admissible := by
    intro trace hadm
    cases hadm with
    | inl hjump =>
        left
        simpa [hjump] using erase_multiStageProtectedJumpTrace
    | inr hadd =>
        right
        simpa [hadd] using erase_multiStageProtectedAddTrace
  acceptance := by
    intro trace _
    constructor <;> intro h <;> exact h

theorem multiStagePackingToProtectedStage_exact :
    exactTraceRecovery multiStagePackingToProtectedStage := by
  intro trace hadm
  cases hadm with
  | inl hjump =>
      subst hjump
      constructor
      · intro hsrc
        rcases hsrc with h | h
        · exact Or.inl ⟨rfl, multiStageProtected_jump_trace_exact.mp h.2⟩
        · cases h.1
      · intro hdst
        rcases hdst with h | h
        · exact Or.inl ⟨rfl, multiStageProtected_jump_trace_exact.mpr h.2⟩
        · cases h.1
  | inr hadd =>
      subst hadd
      constructor
      · intro hsrc
        rcases hsrc with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, multiStageProtected_add_trace_exact.mp h.2⟩
      · intro hdst
        rcases hdst with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, multiStageProtected_add_trace_exact.mpr h.2⟩

def multiStageModuleBackedProtectedPipeline :
    TraceRecoveryStage MultiStageProtectedVMVisible WeakVMVisible :=
  composeTraceRecoveryStages
    multiStagePackingToProtectedStage
    moduleBackedProtectedPipeline
    multiStageModuleCompatibility

theorem multiStageModuleBackedProtectedPipeline_exact :
    exactTraceRecovery multiStageModuleBackedProtectedPipeline := by
  exact compose_exact_trace_recovery_stages
    multiStagePackingToProtectedStage
    moduleBackedProtectedPipeline
    multiStageModuleCompatibility
    multiStagePackingToProtectedStage_exact
    moduleBackedProtectedPipeline_exact

example :
    multiStageModuleBackedProtectedPipeline.sourceAccepts multiStageProtectedJumpTrace <->
      multiStageModuleBackedProtectedPipeline.targetAccepts semanticJumpTrace := by
  simpa [multiStageModuleBackedProtectedPipeline, multiStageProtectedAccepts, semanticLayerAccepts]
    using multiStageModuleBackedProtectedPipeline_exact
      (trace := multiStageProtectedJumpTrace) (Or.inl rfl)

example :
    multiStageModuleBackedProtectedPipeline.sourceAccepts multiStageProtectedAddTrace <->
      multiStageModuleBackedProtectedPipeline.targetAccepts semanticAddTrace := by
  simpa [multiStageModuleBackedProtectedPipeline, multiStageProtectedAccepts, semanticLayerAccepts]
    using multiStageModuleBackedProtectedPipeline_exact
      (trace := multiStageProtectedAddTrace) (Or.inr rfl)

end ObfuscationMath.Examples.MultiStageModuleBackedCompositionToy
