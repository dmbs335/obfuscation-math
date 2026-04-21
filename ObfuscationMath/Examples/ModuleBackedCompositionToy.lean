import ObfuscationMath.Theorems.CompositionRecoverability
import ObfuscationMath.Applied.VM.DispatcherSemanticProjection

namespace ObfuscationMath.Examples.ModuleBackedCompositionToy

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Theorems.CompositionRecoverability
open ObfuscationMath.Applied.VM.DispatcherPracticalQuotient
open ObfuscationMath.Applied.VM.DispatcherSemanticProjection
open ObfuscationMath.Applied.VM.WeakDispatcherQuotient

inductive ProtectedVMVisible where
  | writePayload
  | resolveImports
  | jumpOEP
  | loadHandler
  | pushLit
  | dispatch
  | jumpZero
  | add
deriving DecidableEq, Repr

inductive ProtectedVMState where
  | zeroStubEntry
  | zeroStubWritten
  | zeroStubResolved
  | nonzeroStubEntry
  | nonzeroStubWritten
  | nonzeroStubResolved
  | vm (s : VMState)
deriving DecidableEq, Repr

def liftVMVisible : VMVisible -> ProtectedVMVisible
  | VMVisible.loadHandler => ProtectedVMVisible.loadHandler
  | VMVisible.pushLit => ProtectedVMVisible.pushLit
  | VMVisible.dispatch => ProtectedVMVisible.dispatch
  | VMVisible.jumpZero => ProtectedVMVisible.jumpZero
  | VMVisible.add => ProtectedVMVisible.add

def liftVMTrace : Trace VMVisible -> Trace ProtectedVMVisible
  | [] => []
  | act :: rest => liftVMVisible act :: liftVMTrace rest

def erasePackingNoise : ProtectedVMVisible -> Option VMVisible
  | ProtectedVMVisible.writePayload => none
  | ProtectedVMVisible.resolveImports => none
  | ProtectedVMVisible.jumpOEP => none
  | ProtectedVMVisible.loadHandler => some VMVisible.loadHandler
  | ProtectedVMVisible.pushLit => some VMVisible.pushLit
  | ProtectedVMVisible.dispatch => some VMVisible.dispatch
  | ProtectedVMVisible.jumpZero => some VMVisible.jumpZero
  | ProtectedVMVisible.add => some VMVisible.add

def erasePackingTrace : Trace ProtectedVMVisible -> Trace VMVisible
  | [] => []
  | act :: rest =>
      match erasePackingNoise act with
      | none => erasePackingTrace rest
      | some act' => act' :: erasePackingTrace rest

def packingPrefix : Trace ProtectedVMVisible :=
  [ ProtectedVMVisible.writePayload
  , ProtectedVMVisible.resolveImports
  , ProtectedVMVisible.jumpOEP
  ]

def protectedJumpTrace : Trace ProtectedVMVisible :=
  packingPrefix ++ liftVMTrace hostJumpTrace

def protectedAddTrace : Trace ProtectedVMVisible :=
  packingPrefix ++ liftVMTrace hostAddTrace

def liftVMEdge :
    VMState × (VMVisible × VMState) ->
      ProtectedVMState × (ProtectedVMVisible × ProtectedVMState)
  | (src, (act, dst)) => (ProtectedVMState.vm src, (liftVMVisible act, ProtectedVMState.vm dst))

def protectedPrefixEdges : ObservableGraph ProtectedVMState ProtectedVMVisible :=
  [ (ProtectedVMState.zeroStubEntry,
      (ProtectedVMVisible.writePayload, ProtectedVMState.zeroStubWritten))
  , (ProtectedVMState.zeroStubWritten,
      (ProtectedVMVisible.resolveImports, ProtectedVMState.zeroStubResolved))
  , (ProtectedVMState.zeroStubResolved,
      (ProtectedVMVisible.jumpOEP, ProtectedVMState.vm VMState.entryZeroClean))
  , (ProtectedVMState.nonzeroStubEntry,
      (ProtectedVMVisible.writePayload, ProtectedVMState.nonzeroStubWritten))
  , (ProtectedVMState.nonzeroStubWritten,
      (ProtectedVMVisible.resolveImports, ProtectedVMState.nonzeroStubResolved))
  , (ProtectedVMState.nonzeroStubResolved,
      (ProtectedVMVisible.jumpOEP, ProtectedVMState.vm VMState.entryNonzeroClean))
  ]

def protectedVMGraph : ObservableGraph ProtectedVMState ProtectedVMVisible :=
  protectedPrefixEdges ++ vmGraph.map liftVMEdge

def vmViewOfState : ProtectedVMState -> VMState
  | ProtectedVMState.zeroStubEntry => VMState.entryZeroClean
  | ProtectedVMState.zeroStubWritten => VMState.entryZeroClean
  | ProtectedVMState.zeroStubResolved => VMState.entryZeroClean
  | ProtectedVMState.nonzeroStubEntry => VMState.entryNonzeroClean
  | ProtectedVMState.nonzeroStubWritten => VMState.entryNonzeroClean
  | ProtectedVMState.nonzeroStubResolved => VMState.entryNonzeroClean
  | ProtectedVMState.vm s => s

theorem erase_liftVMTrace (trace : Trace VMVisible) :
    erasePackingTrace (liftVMTrace trace) = trace := by
  induction trace with
  | nil =>
      rfl
  | cons act rest ih =>
      cases act <;> simp [liftVMTrace, erasePackingTrace, erasePackingNoise, liftVMVisible, ih]

theorem erase_protectedJumpTrace :
    erasePackingTrace protectedJumpTrace = hostJumpTrace := by
  simpa [protectedJumpTrace, packingPrefix, erasePackingTrace] using
    erase_liftVMTrace hostJumpTrace

theorem erase_protectedAddTrace :
    erasePackingTrace protectedAddTrace = hostAddTrace := by
  simpa [protectedAddTrace, packingPrefix, erasePackingTrace] using
    erase_liftVMTrace hostAddTrace

theorem liftedVmEdge_mem
    {src : VMState} {act : VMVisible} {dst : VMState} :
    observableGraphHasEdge vmGraph src act dst ->
    observableGraphHasEdge protectedVMGraph
      (ProtectedVMState.vm src) (liftVMVisible act) (ProtectedVMState.vm dst) := by
  intro hedge
  rw [observableGraphHasEdge, protectedVMGraph]
  apply List.mem_append.mpr
  right
  apply List.mem_map.mpr
  exact ⟨(src, (act, dst)), hedge, rfl⟩

theorem protectedEdge_projects_to_vm
    {src : ProtectedVMState} {act : ProtectedVMVisible} {dst : ProtectedVMState} :
    observableGraphHasEdge protectedVMGraph src act dst ->
    match erasePackingNoise act with
    | none => vmViewOfState src = vmViewOfState dst
    | some act' =>
        observableGraphHasEdge vmGraph (vmViewOfState src) act' (vmViewOfState dst) := by
  intro hedge
  rw [observableGraphHasEdge, protectedVMGraph] at hedge
  rcases List.mem_append.mp hedge with hstub | hvm
  · rw [protectedPrefixEdges] at hstub
    rcases List.mem_cons.mp hstub with h | hstub
    · cases h
      rfl
    rcases List.mem_cons.mp hstub with h | hstub
    · cases h
      rfl
    rcases List.mem_cons.mp hstub with h | hstub
    · cases h
      rfl
    rcases List.mem_cons.mp hstub with h | hstub
    · cases h
      rfl
    rcases List.mem_cons.mp hstub with h | hstub
    · cases h
      rfl
    rcases List.mem_cons.mp hstub with h | hstub
    · cases h
      rfl
    cases hstub
  · rcases List.mem_map.mp hvm with ⟨edge, hedgeVm, hpair⟩
    rcases edge with ⟨srcVm, edge'⟩
    rcases edge' with ⟨actVm, dstVm⟩
    cases hpair
    cases actVm <;>
      simpa [vmViewOfState, erasePackingNoise, liftVMVisible, observableGraphHasEdge] using hedgeVm

theorem protectedVmTrace_projects_to_vm
    {src : ProtectedVMState} {trace : Trace ProtectedVMVisible} {dst : ProtectedVMState} :
    graphTrace protectedVMGraph src trace dst ->
    graphTrace vmGraph
      (vmViewOfState src) (erasePackingTrace trace) (vmViewOfState dst) := by
  induction trace generalizing src dst with
  | nil =>
      intro htrace
      simpa [graphTrace, erasePackingTrace] using congrArg vmViewOfState htrace
  | cons act rest ih =>
      intro htrace
      rcases htrace with ⟨mid, hedge, hrest⟩
      have hproj := protectedEdge_projects_to_vm hedge
      cases hnoise : erasePackingNoise act with
      | none =>
          have hsame : vmViewOfState src = vmViewOfState mid := by
            simpa [hnoise] using hproj
          have hrest' := ih hrest
          simpa [graphTrace, erasePackingTrace, hnoise, hsame] using hrest'
      | some act' =>
          have hedge' :
              observableGraphHasEdge vmGraph
                (vmViewOfState src) act' (vmViewOfState mid) := by
            simpa [hnoise] using hproj
          have hrest' := ih hrest
          have hstep :
              Exists fun next =>
                observableGraphHasEdge vmGraph
                  (vmViewOfState src) act' next /\
                graphTrace vmGraph next
                  (erasePackingTrace rest) (vmViewOfState dst) :=
            ⟨vmViewOfState mid, hedge', hrest'⟩
          simpa [graphTrace, erasePackingTrace, hnoise] using hstep

theorem protectedVmAcceptsTrace_projects_to_vm
    {src : ProtectedVMState} {trace : Trace ProtectedVMVisible} :
    graphAcceptsTrace protectedVMGraph src trace ->
    graphAcceptsTrace vmGraph (vmViewOfState src) (erasePackingTrace trace) := by
  intro htrace
  rcases htrace with ⟨dst, hgraph⟩
  exact ⟨vmViewOfState dst, protectedVmTrace_projects_to_vm hgraph⟩

theorem liftedVmGraphTrace
    {src : VMState} {trace : Trace VMVisible} {dst : VMState} :
    graphTrace vmGraph src trace dst ->
    graphTrace protectedVMGraph
      (ProtectedVMState.vm src) (liftVMTrace trace) (ProtectedVMState.vm dst) := by
  induction trace generalizing src dst with
  | nil =>
      intro htrace
      simpa [graphTrace, liftVMTrace] using congrArg ProtectedVMState.vm htrace
  | cons act rest ih =>
      intro htrace
      rcases htrace with ⟨mid, hedge, hrest⟩
      have hedge' := liftedVmEdge_mem hedge
      have hrest' := ih hrest
      exact ⟨ProtectedVMState.vm mid, hedge', hrest'⟩

theorem liftedVmGraphAccepts
    {src : VMState} {trace : Trace VMVisible} :
    graphAcceptsTrace vmGraph src trace ->
    graphAcceptsTrace protectedVMGraph
      (ProtectedVMState.vm src) (liftVMTrace trace) := by
  intro htrace
  rcases htrace with ⟨dst, hgraph⟩
  exact ⟨ProtectedVMState.vm dst, liftedVmGraphTrace hgraph⟩

theorem graphTrace_append
    {state vis : Type}
    [DecidableEq state]
    [DecidableEq vis]
    {g : ObservableGraph state vis}
    {src mid dst : state}
    {tracePrefix traceSuffix : Trace vis} :
    graphTrace g src tracePrefix mid ->
    graphTrace g mid traceSuffix dst ->
    graphTrace g src (tracePrefix ++ traceSuffix) dst := by
  intro hprefix hsuffix
  induction tracePrefix generalizing src mid with
  | nil =>
      cases hprefix
      simpa using hsuffix
  | cons act rest ih =>
      rcases hprefix with ⟨next, hedge, hrest⟩
      exact ⟨next, hedge, ih hrest hsuffix⟩

theorem zeroPackingPrefix_reaches_vmEntry :
    graphTrace protectedVMGraph
      ProtectedVMState.zeroStubEntry packingPrefix
      (ProtectedVMState.vm VMState.entryZeroClean) := by
  refine ⟨ProtectedVMState.zeroStubWritten, ?_, ?_⟩
  · rw [observableGraphHasEdge, protectedVMGraph]
    apply List.mem_append.mpr
    left
    exact List.mem_cons_self _ _
  · refine ⟨ProtectedVMState.zeroStubResolved, ?_, ?_⟩
    · rw [observableGraphHasEdge, protectedVMGraph]
      apply List.mem_append.mpr
      left
      exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    · refine ⟨ProtectedVMState.vm VMState.entryZeroClean, ?_, rfl⟩
      rw [observableGraphHasEdge, protectedVMGraph]
      apply List.mem_append.mpr
      left
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))

theorem nonzeroPackingPrefix_reaches_vmEntry :
    graphTrace protectedVMGraph
      ProtectedVMState.nonzeroStubEntry packingPrefix
      (ProtectedVMState.vm VMState.entryNonzeroClean) := by
  refine ⟨ProtectedVMState.nonzeroStubWritten, ?_, ?_⟩
  · rw [observableGraphHasEdge, protectedVMGraph]
    apply List.mem_append.mpr
    left
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self _ _)))
  · refine ⟨ProtectedVMState.nonzeroStubResolved, ?_, ?_⟩
    · rw [observableGraphHasEdge, protectedVMGraph]
      apply List.mem_append.mpr
      left
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
    · refine ⟨ProtectedVMState.vm VMState.entryNonzeroClean, ?_, rfl⟩
      rw [observableGraphHasEdge, protectedVMGraph]
      apply List.mem_append.mpr
      left
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))

theorem protectedVMGraph_accepts_jump_trace :
    graphAcceptsTrace protectedVMGraph
      ProtectedVMState.zeroStubEntry protectedJumpTrace := by
  have hprefix := zeroPackingPrefix_reaches_vmEntry
  have hvm :
      graphAcceptsTrace protectedVMGraph
        (ProtectedVMState.vm VMState.entryZeroClean) (liftVMTrace hostJumpTrace) :=
    liftedVmGraphAccepts entryZero_accepts_jump_trace
  rcases hvm with ⟨dst, htrace⟩
  exact ⟨dst, by
    simpa [protectedJumpTrace] using graphTrace_append hprefix htrace⟩

theorem protectedVMGraph_accepts_add_trace :
    graphAcceptsTrace protectedVMGraph
      ProtectedVMState.nonzeroStubEntry protectedAddTrace := by
  have hprefix := nonzeroPackingPrefix_reaches_vmEntry
  have hvm :
      graphAcceptsTrace protectedVMGraph
        (ProtectedVMState.vm VMState.entryNonzeroClean) (liftVMTrace hostAddTrace) :=
    liftedVmGraphAccepts entryNonzero_accepts_add_trace
  rcases hvm with ⟨dst, htrace⟩
  exact ⟨dst, by
    simpa [protectedAddTrace] using graphTrace_append hprefix htrace⟩

theorem protectedVM_jump_trace_exact :
    graphAcceptsTrace protectedVMGraph
      ProtectedVMState.zeroStubEntry protectedJumpTrace <->
      graphAcceptsTrace vmGraph VMState.entryZeroClean hostJumpTrace := by
  constructor
  · intro htrace
    simpa [erase_protectedJumpTrace] using
      protectedVmAcceptsTrace_projects_to_vm
        (src := ProtectedVMState.zeroStubEntry)
        (trace := protectedJumpTrace)
        htrace
  · intro _
    exact protectedVMGraph_accepts_jump_trace

theorem protectedVM_add_trace_exact :
    graphAcceptsTrace protectedVMGraph
      ProtectedVMState.nonzeroStubEntry protectedAddTrace <->
      graphAcceptsTrace vmGraph VMState.entryNonzeroClean hostAddTrace := by
  constructor
  · intro htrace
    simpa [erase_protectedAddTrace] using
      protectedVmAcceptsTrace_projects_to_vm
        (src := ProtectedVMState.nonzeroStubEntry)
        (trace := protectedAddTrace)
        htrace
  · intro _
    exact protectedVMGraph_accepts_add_trace

def protectedVmAdmissible (trace : Trace ProtectedVMVisible) : Prop :=
  trace = protectedJumpTrace \/ trace = protectedAddTrace

def vmStageAdmissible (trace : Trace VMVisible) : Prop :=
  trace = hostJumpTrace \/ trace = hostAddTrace

def semanticStageAdmissible (trace : Trace WeakVMVisible) : Prop :=
  trace = semanticJumpTrace \/ trace = semanticAddTrace

def protectedVmAccepts : Trace ProtectedVMVisible -> Prop
  | trace =>
      (trace = protectedJumpTrace /\
        graphAcceptsTrace protectedVMGraph ProtectedVMState.zeroStubEntry trace) \/
      (trace = protectedAddTrace /\
        graphAcceptsTrace protectedVMGraph ProtectedVMState.nonzeroStubEntry trace)

def vmLayerAccepts : Trace VMVisible -> Prop
  | trace =>
      (trace = hostJumpTrace /\
        graphAcceptsTrace vmGraph VMState.entryZeroClean trace) \/
      (trace = hostAddTrace /\
        graphAcceptsTrace vmGraph VMState.entryNonzeroClean trace)

def practicalLayerAccepts : Trace VMVisible -> Prop
  | trace =>
      (trace = hostJumpTrace /\
        graphAcceptsTrace practicalCandidateGraph
          (practicalCandidateQuotient.classOf VMState.entryZeroClean) trace) \/
      (trace = hostAddTrace /\
        graphAcceptsTrace practicalCandidateGraph
          (practicalCandidateQuotient.classOf VMState.entryNonzeroClean) trace)

def semanticLayerAccepts : Trace WeakVMVisible -> Prop
  | trace =>
      (trace = semanticJumpTrace /\
        graphAcceptsTrace dispatcherSemanticGraph
          (semanticClassOfPracticalClass
            (practicalCandidateQuotient.classOf VMState.entryZeroClean))
          trace) \/
      (trace = semanticAddTrace /\
        graphAcceptsTrace dispatcherSemanticGraph
          (semanticClassOfPracticalClass
            (practicalCandidateQuotient.classOf VMState.entryNonzeroClean))
          trace)

def packingToVmStage : TraceRecoveryStage ProtectedVMVisible VMVisible where
  admissible := protectedVmAdmissible
  sourceAccepts := protectedVmAccepts
  targetAccepts := vmLayerAccepts
  traceMap := erasePackingTrace
  sound := by
    intro trace hadm hsrc
    cases hadm with
    | inl hjump =>
        subst hjump
        rcases hsrc with h | h
        · exact Or.inl ⟨rfl, (protectedVM_jump_trace_exact.mp h.2)⟩
        · cases h.1
    | inr hadd =>
        subst hadd
        rcases hsrc with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, (protectedVM_add_trace_exact.mp h.2)⟩

def vmToPracticalStage : TraceRecoveryStage VMVisible VMVisible where
  admissible := vmStageAdmissible
  sourceAccepts := vmLayerAccepts
  targetAccepts := practicalLayerAccepts
  traceMap := fun trace => trace
  sound := by
    intro trace hadm hsrc
    cases hadm with
    | inl hjump =>
        subst hjump
        rcases hsrc with h | h
        · exact Or.inl ⟨rfl, practicalCandidate_preserves_jump_trace.mp h.2⟩
        · cases h.1
    | inr hadd =>
        subst hadd
        rcases hsrc with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, practicalCandidate_preserves_add_trace.mp h.2⟩

def practicalToSemanticStage : TraceRecoveryStage VMVisible WeakVMVisible where
  admissible := vmStageAdmissible
  sourceAccepts := practicalLayerAccepts
  targetAccepts := semanticLayerAccepts
  traceMap := eraseDispatcherTrace
  sound := by
    intro trace hadm hsrc
    cases hadm with
    | inl hjump =>
        subst hjump
        rcases hsrc with h | h
        · exact Or.inl ⟨rfl, practicalCandidateGraph_jump_trace_exact.mp h.2⟩
        · cases h.1
    | inr hadd =>
        subst hadd
        rcases hsrc with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, practicalCandidateGraph_add_trace_exact.mp h.2⟩

def packingPracticalCompatibility :
    StageCompatibility packingToVmStage vmToPracticalStage where
  admissible := by
    intro trace hadm
    cases hadm with
    | inl hjump =>
        left
        simpa [hjump] using erase_protectedJumpTrace
    | inr hadd =>
        right
        simpa [hadd] using erase_protectedAddTrace
  acceptance := by
    intro trace _
    constructor <;> intro h <;> exact h

def practicalSemanticCompatibility :
    StageCompatibility vmToPracticalStage practicalToSemanticStage where
  admissible := by
    intro trace hadm
    exact hadm
  acceptance := by
    intro trace _
    constructor <;> intro h <;> exact h

theorem packingToVmStage_exact :
    exactTraceRecovery packingToVmStage := by
  intro trace hadm
  cases hadm with
  | inl hjump =>
      subst hjump
      constructor
      · intro hsrc
        rcases hsrc with h | h
        · exact Or.inl ⟨rfl, protectedVM_jump_trace_exact.mp h.2⟩
        · cases h.1
      · intro hdst
        rcases hdst with h | h
        · exact Or.inl ⟨rfl, protectedVM_jump_trace_exact.mpr h.2⟩
        · cases h.1
  | inr hadd =>
      subst hadd
      constructor
      · intro hsrc
        rcases hsrc with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, protectedVM_add_trace_exact.mp h.2⟩
      · intro hdst
        rcases hdst with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, protectedVM_add_trace_exact.mpr h.2⟩

theorem vmToPracticalStage_exact :
    exactTraceRecovery vmToPracticalStage := by
  intro trace hadm
  cases hadm with
  | inl hjump =>
      subst hjump
      constructor
      · intro hsrc
        rcases hsrc with h | h
        · exact Or.inl ⟨rfl, practicalCandidate_preserves_jump_trace.mp h.2⟩
        · cases h.1
      · intro hdst
        rcases hdst with h | h
        · exact Or.inl ⟨rfl, practicalCandidate_preserves_jump_trace.mpr h.2⟩
        · cases h.1
  | inr hadd =>
      subst hadd
      constructor
      · intro hsrc
        rcases hsrc with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, practicalCandidate_preserves_add_trace.mp h.2⟩
      · intro hdst
        rcases hdst with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, practicalCandidate_preserves_add_trace.mpr h.2⟩

theorem practicalToSemanticStage_exact :
    exactTraceRecovery practicalToSemanticStage := by
  intro trace hadm
  cases hadm with
  | inl hjump =>
      subst hjump
      constructor
      · intro hsrc
        rcases hsrc with h | h
        · exact Or.inl ⟨rfl, practicalCandidateGraph_jump_trace_exact.mp h.2⟩
        · cases h.1
      · intro hdst
        rcases hdst with h | h
        · exact Or.inl ⟨rfl, practicalCandidateGraph_jump_trace_exact.mpr h.2⟩
        · cases h.1
  | inr hadd =>
      subst hadd
      constructor
      · intro hsrc
        rcases hsrc with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, practicalCandidateGraph_add_trace_exact.mp h.2⟩
      · intro hdst
        rcases hdst with h | h
        · cases h.1
        · exact Or.inr ⟨rfl, practicalCandidateGraph_add_trace_exact.mpr h.2⟩

def moduleBackedProtectedPipeline :
    TraceRecoveryStage ProtectedVMVisible WeakVMVisible :=
  composeTraceRecoveryStages
    (composeTraceRecoveryStages
      packingToVmStage
      vmToPracticalStage
      packingPracticalCompatibility)
    practicalToSemanticStage
    (compatible_after_composition
      packingToVmStage
      vmToPracticalStage
      practicalToSemanticStage
      packingPracticalCompatibility
      practicalSemanticCompatibility)

theorem moduleBackedProtectedPipeline_exact :
    exactTraceRecovery moduleBackedProtectedPipeline := by
  exact three_stage_exact_trace_recovery
    packingToVmStage
    vmToPracticalStage
    practicalToSemanticStage
    packingPracticalCompatibility
    practicalSemanticCompatibility
    packingToVmStage_exact
    vmToPracticalStage_exact
    practicalToSemanticStage_exact

example :
    moduleBackedProtectedPipeline.sourceAccepts protectedJumpTrace <->
      moduleBackedProtectedPipeline.targetAccepts semanticJumpTrace := by
  simpa [moduleBackedProtectedPipeline, protectedVmAccepts, semanticLayerAccepts]
    using moduleBackedProtectedPipeline_exact
      (trace := protectedJumpTrace) (Or.inl rfl)

example :
    moduleBackedProtectedPipeline.sourceAccepts protectedAddTrace <->
      moduleBackedProtectedPipeline.targetAccepts semanticAddTrace := by
  simpa [moduleBackedProtectedPipeline, protectedVmAccepts, semanticLayerAccepts]
    using moduleBackedProtectedPipeline_exact
      (trace := protectedAddTrace) (Or.inr rfl)

end ObfuscationMath.Examples.ModuleBackedCompositionToy
