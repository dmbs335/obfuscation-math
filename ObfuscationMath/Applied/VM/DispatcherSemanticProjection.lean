import ObfuscationMath.Applied.VM.DispatcherPracticalQuotient
import ObfuscationMath.Applied.VM.WeakDispatcherQuotient

namespace ObfuscationMath.Applied.VM.DispatcherSemanticProjection

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Applied.VM.DispatcherPracticalQuotient
open ObfuscationMath.Applied.VM.WeakDispatcherQuotient

def eraseDispatcherNoise : VMVisible -> Option WeakVMVisible
  | VMVisible.loadHandler => none
  | VMVisible.dispatch => none
  | VMVisible.pushLit => some WeakVMVisible.pushLit
  | VMVisible.jumpZero => some WeakVMVisible.jumpZero
  | VMVisible.add => some WeakVMVisible.add

def eraseDispatcherTrace : Trace VMVisible -> Trace WeakVMVisible
  | [] => []
  | act :: rest =>
      match eraseDispatcherNoise act with
      | none => eraseDispatcherTrace rest
      | some act' => act' :: eraseDispatcherTrace rest

def semanticClassOfState : VMState -> WeakVMClass
  | VMState.entryZeroClean => WeakVMClass.pushZero
  | VMState.entryZeroDirty => WeakVMClass.pushZero
  | VMState.pushZeroHandler => WeakVMClass.pushZero
  | VMState.entryNonzeroClean => WeakVMClass.pushNonzero
  | VMState.entryNonzeroDirty => WeakVMClass.pushNonzero
  | VMState.pushNonzeroHandler => WeakVMClass.pushNonzero
  | VMState.branchZeroDispatch => WeakVMClass.zeroResult
  | VMState.jumpZeroHandler => WeakVMClass.zeroResult
  | VMState.branchNonzeroDispatch => WeakVMClass.nonzeroResult
  | VMState.addHandler => WeakVMClass.nonzeroResult
  | VMState.halt => WeakVMClass.halt

def dispatcherSemanticGraph : ObservableGraph WeakVMClass WeakVMVisible :=
  [ (WeakVMClass.pushZero, (WeakVMVisible.pushLit, WeakVMClass.zeroResult))
  , (WeakVMClass.pushNonzero, (WeakVMVisible.pushLit, WeakVMClass.nonzeroResult))
  , (WeakVMClass.zeroResult, (WeakVMVisible.jumpZero, WeakVMClass.halt))
  , (WeakVMClass.nonzeroResult, (WeakVMVisible.add, WeakVMClass.halt))
  ]

def hostJumpTrace : Trace VMVisible :=
  [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.jumpZero]

def hostAddTrace : Trace VMVisible :=
  [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.add]

def semanticJumpTrace : Trace WeakVMVisible :=
  [WeakVMVisible.pushLit, WeakVMVisible.jumpZero]

def semanticAddTrace : Trace WeakVMVisible :=
  [WeakVMVisible.pushLit, WeakVMVisible.add]

theorem erase_hostJumpTrace :
    eraseDispatcherTrace hostJumpTrace = semanticJumpTrace := by
  rfl

theorem erase_hostAddTrace :
    eraseDispatcherTrace hostAddTrace = semanticAddTrace := by
  rfl

theorem dispatcherEdge_projects_to_semantic
    {src : VMState} {act : VMVisible} {dst : VMState} :
    observableGraphHasEdge vmGraph src act dst ->
    match eraseDispatcherNoise act with
    | none => semanticClassOfState src = semanticClassOfState dst
    | some act' =>
        observableGraphHasEdge dispatcherSemanticGraph
          (semanticClassOfState src) act' (semanticClassOfState dst) := by
  intro hedge
  rw [observableGraphHasEdge, vmGraph] at hedge
  rcases List.mem_cons.mp hedge with h | hedge
  · cases h
    rfl
  rcases List.mem_cons.mp hedge with h | hedge
  · cases h
    rfl
  rcases List.mem_cons.mp hedge with h | hedge
  · cases h
    rfl
  rcases List.mem_cons.mp hedge with h | hedge
  · cases h
    rfl
  rcases List.mem_cons.mp hedge with h | hedge
  · cases h
    exact List.mem_cons_self _ _
  rcases List.mem_cons.mp hedge with h | hedge
  · cases h
    exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
  rcases List.mem_cons.mp hedge with h | hedge
  · cases h
    rfl
  rcases List.mem_cons.mp hedge with h | hedge
  · cases h
    rfl
  rcases List.mem_cons.mp hedge with h | hedge
  · cases h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
  rcases List.mem_cons.mp hedge with h | hedge
  · cases h
    exact List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
  cases hedge

theorem dispatcher_tau_edge_is_semantic_stutter
    {src : VMState} {act : VMVisible} {dst : VMState} :
    observableGraphHasEdge vmGraph src act dst ->
    eraseDispatcherNoise act = none ->
    semanticClassOfState src = semanticClassOfState dst := by
  intro hedge htau
  simpa [htau] using
    dispatcherEdge_projects_to_semantic (src := src) (act := act) (dst := dst) hedge

theorem dispatcher_visible_edge_projects_exactly
    {src : VMState} {act : VMVisible} {dst : VMState} {vis : WeakVMVisible} :
    observableGraphHasEdge vmGraph src act dst ->
    eraseDispatcherNoise act = some vis ->
    observableGraphHasEdge dispatcherSemanticGraph
      (semanticClassOfState src) vis (semanticClassOfState dst) := by
  intro hedge hvis
  simpa [hvis] using
    dispatcherEdge_projects_to_semantic (src := src) (act := act) (dst := dst) hedge

theorem vmGraphTrace_projects_to_semantic
    {src : VMState} {trace : Trace VMVisible} {dst : VMState} :
    graphTrace vmGraph src trace dst ->
    graphTrace dispatcherSemanticGraph
      (semanticClassOfState src) (eraseDispatcherTrace trace) (semanticClassOfState dst) := by
  induction trace generalizing src dst with
  | nil =>
      intro htrace
      simpa [graphTrace, eraseDispatcherTrace] using congrArg semanticClassOfState htrace
  | cons act rest ih =>
      intro htrace
      rcases htrace with ⟨mid, hedge, hrest⟩
      have hproj := dispatcherEdge_projects_to_semantic hedge
      cases hnoise : eraseDispatcherNoise act with
      | none =>
          have hsame : semanticClassOfState src = semanticClassOfState mid := by
            simpa [hnoise] using hproj
          have hrest' := ih hrest
          simpa [graphTrace, eraseDispatcherTrace, hnoise, hsame] using hrest'
      | some act' =>
          have hedge' :
              observableGraphHasEdge dispatcherSemanticGraph
                (semanticClassOfState src) act' (semanticClassOfState mid) := by
            simpa [hnoise] using hproj
          have hrest' := ih hrest
          have hstep :
              Exists fun next =>
            observableGraphHasEdge dispatcherSemanticGraph
              (semanticClassOfState src) act' next /\
            graphTrace dispatcherSemanticGraph next
              (eraseDispatcherTrace rest) (semanticClassOfState dst) :=
            ⟨semanticClassOfState mid, hedge', hrest'⟩
          simpa [graphTrace, eraseDispatcherTrace, hnoise] using hstep

theorem vmGraphAcceptsTrace_projects_to_semantic
    {src : VMState} {trace : Trace VMVisible} :
    graphAcceptsTrace vmGraph src trace ->
    graphAcceptsTrace dispatcherSemanticGraph
      (semanticClassOfState src) (eraseDispatcherTrace trace) := by
  intro htrace
  rcases htrace with ⟨dst, hgraph⟩
  exact ⟨semanticClassOfState dst, vmGraphTrace_projects_to_semantic hgraph⟩

theorem dispatcherSemanticGraph_accepts_jump_trace :
    graphAcceptsTrace dispatcherSemanticGraph
      WeakVMClass.pushZero semanticJumpTrace := by
  refine ⟨WeakVMClass.halt, ?_⟩
  refine ⟨WeakVMClass.zeroResult, ?_, ?_⟩
  · exact List.mem_cons_self _ _
  · refine ⟨WeakVMClass.halt, ?_, rfl⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))

theorem dispatcherSemanticGraph_accepts_add_trace :
    graphAcceptsTrace dispatcherSemanticGraph
      WeakVMClass.pushNonzero semanticAddTrace := by
  refine ⟨WeakVMClass.halt, ?_⟩
  refine ⟨WeakVMClass.nonzeroResult, ?_, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
  · refine ⟨WeakVMClass.halt, ?_, rfl⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))

theorem entryZero_jump_trace_projects_to_semantic :
    graphAcceptsTrace dispatcherSemanticGraph
      (semanticClassOfState VMState.entryZeroClean) semanticJumpTrace := by
  simpa [hostJumpTrace, semanticJumpTrace, erase_hostJumpTrace, semanticClassOfState]
    using vmGraphAcceptsTrace_projects_to_semantic
      (src := VMState.entryZeroClean) (trace := hostJumpTrace) entryZero_accepts_jump_trace

theorem entryNonzero_add_trace_projects_to_semantic :
    graphAcceptsTrace dispatcherSemanticGraph
      (semanticClassOfState VMState.entryNonzeroClean) semanticAddTrace := by
  simpa [hostAddTrace, semanticAddTrace, erase_hostAddTrace, semanticClassOfState]
    using vmGraphAcceptsTrace_projects_to_semantic
      (src := VMState.entryNonzeroClean) (trace := hostAddTrace) entryNonzero_accepts_add_trace

def semanticClassOfPracticalClass : practicalCandidate.Class -> WeakVMClass
  | (VMPhase.entryDispatch, (_, BranchSummary.zero)) => WeakVMClass.pushZero
  | (VMPhase.pushHandler, (_, BranchSummary.zero)) => WeakVMClass.pushZero
  | (VMPhase.entryDispatch, (_, BranchSummary.nonzero)) => WeakVMClass.pushNonzero
  | (VMPhase.pushHandler, (_, BranchSummary.nonzero)) => WeakVMClass.pushNonzero
  | (VMPhase.branchDispatch, (_, BranchSummary.zero)) => WeakVMClass.zeroResult
  | (VMPhase.jumpHandler, (_, BranchSummary.zero)) => WeakVMClass.zeroResult
  | (VMPhase.branchDispatch, (_, BranchSummary.nonzero)) => WeakVMClass.nonzeroResult
  | (VMPhase.addHandler, (_, BranchSummary.nonzero)) => WeakVMClass.nonzeroResult
  | (_, (_, BranchSummary.neutral)) => WeakVMClass.halt
  | (VMPhase.halt, _) => WeakVMClass.halt
  | (VMPhase.jumpHandler, (_, BranchSummary.nonzero)) => WeakVMClass.nonzeroResult
  | (VMPhase.addHandler, (_, BranchSummary.zero)) => WeakVMClass.zeroResult

theorem semanticClassOfPracticalClass_factors_state (s : VMState) :
    semanticClassOfPracticalClass (practicalCandidate.classOf s) = semanticClassOfState s := by
  cases s <;> rfl

theorem practicalCandidateGraph_jump_trace_projects_to_semantic
    (htrace : graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryZeroClean) hostJumpTrace) :
    graphAcceptsTrace dispatcherSemanticGraph
      (semanticClassOfPracticalClass (practicalCandidateQuotient.classOf VMState.entryZeroClean))
      semanticJumpTrace := by
  have hhost : graphAcceptsTrace vmGraph VMState.entryZeroClean hostJumpTrace :=
    practicalCandidate_preserves_jump_trace.mpr htrace
  simpa [hostJumpTrace, semanticJumpTrace, erase_hostJumpTrace,
    practicalCandidateQuotient, practicalCandidate,
    practicalKeyOf, statePhase, stateShape, latentBranch, semanticClassOfPracticalClass,
    semanticClassOfState] using
    vmGraphAcceptsTrace_projects_to_semantic
      (src := VMState.entryZeroClean) (trace := hostJumpTrace) hhost

theorem practicalCandidateGraph_add_trace_projects_to_semantic
    (htrace : graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryNonzeroClean) hostAddTrace) :
    graphAcceptsTrace dispatcherSemanticGraph
      (semanticClassOfPracticalClass (practicalCandidateQuotient.classOf VMState.entryNonzeroClean))
      semanticAddTrace := by
  have hhost : graphAcceptsTrace vmGraph VMState.entryNonzeroClean hostAddTrace :=
    practicalCandidate_preserves_add_trace.mpr htrace
  simpa [hostAddTrace, semanticAddTrace, erase_hostAddTrace,
    practicalCandidateQuotient, practicalCandidate,
    practicalKeyOf, statePhase, stateShape, latentBranch, semanticClassOfPracticalClass,
    semanticClassOfState] using
    vmGraphAcceptsTrace_projects_to_semantic
      (src := VMState.entryNonzeroClean) (trace := hostAddTrace) hhost

theorem practicalCandidateGraph_semantic_jump_trace :
    graphAcceptsTrace dispatcherSemanticGraph
      (semanticClassOfPracticalClass (practicalCandidateQuotient.classOf VMState.entryZeroClean))
      semanticJumpTrace := by
  exact practicalCandidateGraph_jump_trace_projects_to_semantic
    practicalCandidateGraph_accepts_jump_trace

theorem practicalCandidateGraph_semantic_add_trace :
    graphAcceptsTrace dispatcherSemanticGraph
      (semanticClassOfPracticalClass (practicalCandidateQuotient.classOf VMState.entryNonzeroClean))
      semanticAddTrace := by
  exact practicalCandidateGraph_add_trace_projects_to_semantic
    practicalCandidateGraph_accepts_add_trace

theorem practicalCandidateGraph_jump_trace_exact :
    graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryZeroClean)
      hostJumpTrace <->
      graphAcceptsTrace dispatcherSemanticGraph
        (semanticClassOfPracticalClass (practicalCandidateQuotient.classOf VMState.entryZeroClean))
        semanticJumpTrace := by
  constructor
  · exact practicalCandidateGraph_jump_trace_projects_to_semantic
  · intro _
    exact practicalCandidateGraph_accepts_jump_trace

theorem practicalCandidateGraph_add_trace_exact :
    graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryNonzeroClean)
      hostAddTrace <->
      graphAcceptsTrace dispatcherSemanticGraph
        (semanticClassOfPracticalClass (practicalCandidateQuotient.classOf VMState.entryNonzeroClean))
        semanticAddTrace := by
  constructor
  · exact practicalCandidateGraph_add_trace_projects_to_semantic
  · intro _
    exact practicalCandidateGraph_accepts_add_trace

end ObfuscationMath.Applied.VM.DispatcherSemanticProjection
