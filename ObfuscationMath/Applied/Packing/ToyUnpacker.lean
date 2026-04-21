import ObfuscationMath.Core.ObservableTrace

namespace ObfuscationMath.Applied.Packing.ToyUnpacker

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace

inductive PackedVisible where
  | writePayload
  | resolveImports
  | jumpOEP
  | branch
  | ret
deriving DecidableEq, Repr

inductive PackedState where
  | stubEntry
  | stubWritten
  | stubResolved
  | oep
  | payloadBranch
  | halt
deriving DecidableEq, Repr

inductive PayloadState where
  | entry
  | branchTaken
  | halt
deriving DecidableEq, Repr

inductive ImageStage where
  | packed
  | quiescent
deriving DecidableEq, Repr

def packedHostGraph : ObservableGraph PackedState PackedVisible :=
  [ (PackedState.stubEntry, (PackedVisible.writePayload, PackedState.stubWritten))
  , (PackedState.stubWritten, (PackedVisible.resolveImports, PackedState.stubResolved))
  , (PackedState.stubResolved, (PackedVisible.jumpOEP, PackedState.oep))
  , (PackedState.oep, (PackedVisible.branch, PackedState.payloadBranch))
  , (PackedState.oep, (PackedVisible.ret, PackedState.halt))
  , (PackedState.payloadBranch, (PackedVisible.ret, PackedState.halt))
  ]

def payloadGraph : ObservableGraph PayloadState PackedVisible :=
  [ (PayloadState.entry, (PackedVisible.branch, PayloadState.branchTaken))
  , (PayloadState.entry, (PackedVisible.ret, PayloadState.halt))
  , (PayloadState.branchTaken, (PackedVisible.ret, PayloadState.halt))
  ]

def imageStageOf : PackedState -> ImageStage
  | PackedState.stubEntry => ImageStage.packed
  | PackedState.stubWritten => ImageStage.packed
  | PackedState.stubResolved => ImageStage.packed
  | PackedState.oep => ImageStage.quiescent
  | PackedState.payloadBranch => ImageStage.quiescent
  | PackedState.halt => ImageStage.quiescent

def payloadViewOfState : PackedState -> PayloadState
  | PackedState.stubEntry => PayloadState.entry
  | PackedState.stubWritten => PayloadState.entry
  | PackedState.stubResolved => PayloadState.entry
  | PackedState.oep => PayloadState.entry
  | PackedState.payloadBranch => PayloadState.branchTaken
  | PackedState.halt => PayloadState.halt

def eraseUnpackingNoise : PackedVisible -> Option PackedVisible
  | PackedVisible.writePayload => none
  | PackedVisible.resolveImports => none
  | PackedVisible.jumpOEP => none
  | PackedVisible.branch => some PackedVisible.branch
  | PackedVisible.ret => some PackedVisible.ret

def eraseUnpackingTrace : Trace PackedVisible -> Trace PackedVisible
  | [] => []
  | act :: rest =>
      match eraseUnpackingNoise act with
      | none => eraseUnpackingTrace rest
      | some act' => act' :: eraseUnpackingTrace rest

def unpackingPrefix : Trace PackedVisible :=
  [PackedVisible.writePayload, PackedVisible.resolveImports, PackedVisible.jumpOEP]

def payloadBranchTrace : Trace PackedVisible :=
  [PackedVisible.branch, PackedVisible.ret]

def payloadFallthroughTrace : Trace PackedVisible :=
  [PackedVisible.ret]

theorem erase_unpackingPrefix :
    eraseUnpackingTrace unpackingPrefix = [] := by
  rfl

theorem erase_payloadBranchTrace :
    eraseUnpackingTrace (unpackingPrefix ++ payloadBranchTrace) = payloadBranchTrace := by
  rfl

theorem erase_payloadFallthroughTrace :
    eraseUnpackingTrace (unpackingPrefix ++ payloadFallthroughTrace) = payloadFallthroughTrace := by
  rfl

theorem eventual_quiescent_image :
    graphTrace packedHostGraph PackedState.stubEntry unpackingPrefix PackedState.oep := by
  refine ⟨PackedState.stubWritten, ?_, ?_⟩
  · exact List.mem_cons_self _ _
  · refine ⟨PackedState.stubResolved, ?_, ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    · refine ⟨PackedState.oep, ?_, rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))

theorem packedEdge_projects_to_payload
    {src : PackedState} {act : PackedVisible} {dst : PackedState} :
    observableGraphHasEdge packedHostGraph src act dst ->
    match eraseUnpackingNoise act with
    | none => payloadViewOfState src = payloadViewOfState dst
    | some act' =>
        observableGraphHasEdge payloadGraph
          (payloadViewOfState src) act' (payloadViewOfState dst) := by
  intro hedge
  rw [observableGraphHasEdge, packedHostGraph] at hedge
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
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  cases hedge

theorem packedTrace_projects_to_payload
    {src : PackedState} {trace : Trace PackedVisible} {dst : PackedState} :
    graphTrace packedHostGraph src trace dst ->
    graphTrace payloadGraph
      (payloadViewOfState src) (eraseUnpackingTrace trace) (payloadViewOfState dst) := by
  induction trace generalizing src dst with
  | nil =>
      intro htrace
      simpa [graphTrace, eraseUnpackingTrace] using congrArg payloadViewOfState htrace
  | cons act rest ih =>
      intro htrace
      rcases htrace with ⟨mid, hedge, hrest⟩
      have hproj := packedEdge_projects_to_payload hedge
      cases hnoise : eraseUnpackingNoise act with
      | none =>
          have hsame : payloadViewOfState src = payloadViewOfState mid := by
            simpa [hnoise] using hproj
          have hrest' := ih hrest
          simpa [graphTrace, eraseUnpackingTrace, hnoise, hsame] using hrest'
      | some act' =>
          have hedge' :
              observableGraphHasEdge payloadGraph
                (payloadViewOfState src) act' (payloadViewOfState mid) := by
            simpa [hnoise] using hproj
          have hrest' := ih hrest
          have hstep :
              Exists fun next =>
                observableGraphHasEdge payloadGraph
                  (payloadViewOfState src) act' next /\
                graphTrace payloadGraph next
                  (eraseUnpackingTrace rest) (payloadViewOfState dst) :=
            ⟨payloadViewOfState mid, hedge', hrest'⟩
          simpa [graphTrace, eraseUnpackingTrace, hnoise] using hstep

theorem packedAcceptsTrace_projects_to_payload
    {src : PackedState} {trace : Trace PackedVisible} :
    graphAcceptsTrace packedHostGraph src trace ->
    graphAcceptsTrace payloadGraph
      (payloadViewOfState src) (eraseUnpackingTrace trace) := by
  intro htrace
  rcases htrace with ⟨dst, hgraph⟩
  exact ⟨payloadViewOfState dst, packedTrace_projects_to_payload hgraph⟩

theorem payloadGraph_accepts_branch_trace :
    graphAcceptsTrace payloadGraph PayloadState.entry payloadBranchTrace := by
  refine ⟨PayloadState.halt, ?_⟩
  refine ⟨PayloadState.branchTaken, ?_, ?_⟩
  · exact List.mem_cons_self _ _
  · refine ⟨PayloadState.halt, ?_, rfl⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

theorem payloadGraph_accepts_fallthrough_trace :
    graphAcceptsTrace payloadGraph PayloadState.entry payloadFallthroughTrace := by
  refine ⟨PayloadState.halt, ?_⟩
  exact ⟨PayloadState.halt, List.mem_cons_of_mem _ (List.mem_cons_self _ _), rfl⟩

theorem packedHostGraph_accepts_branch_trace :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry
      (unpackingPrefix ++ payloadBranchTrace) := by
  refine ⟨PackedState.halt, ?_⟩
  refine ⟨PackedState.stubWritten, ?_, ?_⟩
  · exact List.mem_cons_self _ _
  · refine ⟨PackedState.stubResolved, ?_, ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    · refine ⟨PackedState.oep, ?_, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      · refine ⟨PackedState.payloadBranch, ?_, ?_⟩
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
        · refine ⟨PackedState.halt, ?_, rfl⟩
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))

theorem packedHostGraph_accepts_fallthrough_trace :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry
      (unpackingPrefix ++ payloadFallthroughTrace) := by
  refine ⟨PackedState.halt, ?_⟩
  refine ⟨PackedState.stubWritten, ?_, ?_⟩
  · exact List.mem_cons_self _ _
  · refine ⟨PackedState.stubResolved, ?_, ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    · refine ⟨PackedState.oep, ?_, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      · refine ⟨PackedState.halt, ?_, rfl⟩
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))

theorem unpacked_oep_accepts_branch_trace :
    graphAcceptsTrace packedHostGraph PackedState.oep payloadBranchTrace := by
  refine ⟨PackedState.halt, ?_⟩
  refine ⟨PackedState.payloadBranch, ?_, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
  · refine ⟨PackedState.halt, ?_, rfl⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))

theorem unpacked_oep_accepts_fallthrough_trace :
    graphAcceptsTrace packedHostGraph PackedState.oep payloadFallthroughTrace := by
  refine ⟨PackedState.halt, ?_⟩
  exact ⟨PackedState.halt, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))), rfl⟩

theorem quiescent_payload_recoverable
    {src : PackedState} {trace : Trace PackedVisible} :
    imageStageOf src = ImageStage.quiescent ->
    graphAcceptsTrace packedHostGraph src trace ->
    graphAcceptsTrace payloadGraph
      (payloadViewOfState src) (eraseUnpackingTrace trace) := by
  intro _ htrace
  exact packedAcceptsTrace_projects_to_payload htrace

theorem stagewise_recoverability_after_unpacking
    {trace : Trace PackedVisible} :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry (unpackingPrefix ++ trace) ->
    graphAcceptsTrace payloadGraph PayloadState.entry (eraseUnpackingTrace trace) := by
  intro htrace
  simpa [unpackingPrefix, eraseUnpackingTrace] using
    packedAcceptsTrace_projects_to_payload
      (src := PackedState.stubEntry)
      (trace := unpackingPrefix ++ trace)
      htrace

theorem stagewise_empty_trace_exact :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry unpackingPrefix <->
      graphAcceptsTrace payloadGraph PayloadState.entry [] := by
  constructor
  · intro _
    exact ⟨PayloadState.entry, rfl⟩
  · intro _
    exact ⟨PackedState.oep, eventual_quiescent_image⟩

theorem stagewise_branch_trace_exact :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry
      (unpackingPrefix ++ payloadBranchTrace) <->
      graphAcceptsTrace payloadGraph PayloadState.entry payloadBranchTrace := by
  constructor
  · intro htrace
    simpa [erase_payloadBranchTrace] using
      stagewise_recoverability_after_unpacking
        (trace := payloadBranchTrace)
        htrace
  · intro _
    exact packedHostGraph_accepts_branch_trace

theorem stagewise_fallthrough_trace_exact :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry
      (unpackingPrefix ++ payloadFallthroughTrace) <->
      graphAcceptsTrace payloadGraph PayloadState.entry payloadFallthroughTrace := by
  constructor
  · intro htrace
    simpa [erase_payloadFallthroughTrace] using
      stagewise_recoverability_after_unpacking
        (trace := payloadFallthroughTrace)
        htrace
  · intro _
    exact packedHostGraph_accepts_fallthrough_trace

end ObfuscationMath.Applied.Packing.ToyUnpacker
