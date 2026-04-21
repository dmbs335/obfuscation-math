import ObfuscationMath.Core.ObservableTrace

namespace ObfuscationMath.Applied.Packing.MultiStageUnpacker

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace

inductive MultiPackedVisible where
  | writeStage1
  | jumpStage1
  | decryptStage2
  | jumpFinal
  | branch
  | ret
deriving DecidableEq, Repr

inductive MultiPackedState where
  | stubEntry
  | stubWritten
  | stage1OEP
  | stage2Decoded
  | finalOEP
  | payloadBranch
  | halt
deriving DecidableEq, Repr

inductive FinalPayloadState where
  | entry
  | branchTaken
  | halt
deriving DecidableEq, Repr

inductive MultiImageStage where
  | packed
  | intermediate
  | quiescent
deriving DecidableEq, Repr

def multiPackedHostGraph : ObservableGraph MultiPackedState MultiPackedVisible :=
  [ (MultiPackedState.stubEntry, (MultiPackedVisible.writeStage1, MultiPackedState.stubWritten))
  , (MultiPackedState.stubWritten, (MultiPackedVisible.jumpStage1, MultiPackedState.stage1OEP))
  , (MultiPackedState.stage1OEP, (MultiPackedVisible.decryptStage2, MultiPackedState.stage2Decoded))
  , (MultiPackedState.stage2Decoded, (MultiPackedVisible.jumpFinal, MultiPackedState.finalOEP))
  , (MultiPackedState.finalOEP, (MultiPackedVisible.branch, MultiPackedState.payloadBranch))
  , (MultiPackedState.finalOEP, (MultiPackedVisible.ret, MultiPackedState.halt))
  , (MultiPackedState.payloadBranch, (MultiPackedVisible.ret, MultiPackedState.halt))
  ]

def finalPayloadGraph : ObservableGraph FinalPayloadState MultiPackedVisible :=
  [ (FinalPayloadState.entry, (MultiPackedVisible.branch, FinalPayloadState.branchTaken))
  , (FinalPayloadState.entry, (MultiPackedVisible.ret, FinalPayloadState.halt))
  , (FinalPayloadState.branchTaken, (MultiPackedVisible.ret, FinalPayloadState.halt))
  ]

def imageStageOf : MultiPackedState -> MultiImageStage
  | MultiPackedState.stubEntry => MultiImageStage.packed
  | MultiPackedState.stubWritten => MultiImageStage.packed
  | MultiPackedState.stage1OEP => MultiImageStage.intermediate
  | MultiPackedState.stage2Decoded => MultiImageStage.intermediate
  | MultiPackedState.finalOEP => MultiImageStage.quiescent
  | MultiPackedState.payloadBranch => MultiImageStage.quiescent
  | MultiPackedState.halt => MultiImageStage.quiescent

def payloadViewOfState : MultiPackedState -> FinalPayloadState
  | MultiPackedState.stubEntry => FinalPayloadState.entry
  | MultiPackedState.stubWritten => FinalPayloadState.entry
  | MultiPackedState.stage1OEP => FinalPayloadState.entry
  | MultiPackedState.stage2Decoded => FinalPayloadState.entry
  | MultiPackedState.finalOEP => FinalPayloadState.entry
  | MultiPackedState.payloadBranch => FinalPayloadState.branchTaken
  | MultiPackedState.halt => FinalPayloadState.halt

def eraseRevealNoise : MultiPackedVisible -> Option MultiPackedVisible
  | MultiPackedVisible.writeStage1 => none
  | MultiPackedVisible.jumpStage1 => none
  | MultiPackedVisible.decryptStage2 => none
  | MultiPackedVisible.jumpFinal => none
  | MultiPackedVisible.branch => some MultiPackedVisible.branch
  | MultiPackedVisible.ret => some MultiPackedVisible.ret

def eraseRevealTrace : Trace MultiPackedVisible -> Trace MultiPackedVisible
  | [] => []
  | act :: rest =>
      match eraseRevealNoise act with
      | none => eraseRevealTrace rest
      | some act' => act' :: eraseRevealTrace rest

def firstRevealPrefix : Trace MultiPackedVisible :=
  [MultiPackedVisible.writeStage1, MultiPackedVisible.jumpStage1]

def secondRevealPrefix : Trace MultiPackedVisible :=
  [MultiPackedVisible.decryptStage2, MultiPackedVisible.jumpFinal]

def fullRevealPrefix : Trace MultiPackedVisible :=
  firstRevealPrefix ++ secondRevealPrefix

def payloadBranchTrace : Trace MultiPackedVisible :=
  [MultiPackedVisible.branch, MultiPackedVisible.ret]

def payloadFallthroughTrace : Trace MultiPackedVisible :=
  [MultiPackedVisible.ret]

theorem erase_fullRevealPrefix :
    eraseRevealTrace fullRevealPrefix = [] := by
  rfl

theorem erase_multistage_payloadBranchTrace :
    eraseRevealTrace (fullRevealPrefix ++ payloadBranchTrace) = payloadBranchTrace := by
  rfl

theorem erase_multistage_payloadFallthroughTrace :
    eraseRevealTrace (fullRevealPrefix ++ payloadFallthroughTrace) = payloadFallthroughTrace := by
  rfl

theorem first_reveal_reaches_intermediate_oep :
    graphTrace multiPackedHostGraph
      MultiPackedState.stubEntry firstRevealPrefix MultiPackedState.stage1OEP := by
  exact Exists.intro MultiPackedState.stubWritten
    (And.intro
      (List.mem_cons_self _ _)
      (Exists.intro MultiPackedState.stage1OEP
        (And.intro
          (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
          rfl)))

theorem first_reveal_not_yet_quiescent :
    imageStageOf MultiPackedState.stage1OEP = MultiImageStage.intermediate := by
  rfl

theorem second_reveal_reaches_final_oep :
    graphTrace multiPackedHostGraph
      MultiPackedState.stage1OEP secondRevealPrefix MultiPackedState.finalOEP := by
  exact Exists.intro MultiPackedState.stage2Decoded
    (And.intro
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
      (Exists.intro MultiPackedState.finalOEP
        (And.intro
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
          rfl)))

theorem eventual_final_quiescent_image :
    graphTrace multiPackedHostGraph
      MultiPackedState.stubEntry fullRevealPrefix MultiPackedState.finalOEP := by
  exact Exists.intro MultiPackedState.stubWritten
    (And.intro
      (List.mem_cons_self _ _)
      (Exists.intro MultiPackedState.stage1OEP
        (And.intro
          (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
          (Exists.intro MultiPackedState.stage2Decoded
            (And.intro
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
              (Exists.intro MultiPackedState.finalOEP
                (And.intro
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
                  rfl)))))))

theorem multiPackedEdge_projects_to_payload
    {src : MultiPackedState} {act : MultiPackedVisible} {dst : MultiPackedState} :
    observableGraphHasEdge multiPackedHostGraph src act dst ->
    match eraseRevealNoise act with
    | none => payloadViewOfState src = payloadViewOfState dst
    | some act' =>
        observableGraphHasEdge finalPayloadGraph
          (payloadViewOfState src) act' (payloadViewOfState dst) := by
  intro hedge
  rw [observableGraphHasEdge, multiPackedHostGraph] at hedge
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
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  cases hedge

theorem multiPackedTrace_projects_to_payload
    {src : MultiPackedState} {trace : Trace MultiPackedVisible} {dst : MultiPackedState} :
    graphTrace multiPackedHostGraph src trace dst ->
    graphTrace finalPayloadGraph
      (payloadViewOfState src) (eraseRevealTrace trace) (payloadViewOfState dst) := by
  induction trace generalizing src dst with
  | nil =>
      intro htrace
      simpa [graphTrace, eraseRevealTrace] using congrArg payloadViewOfState htrace
  | cons act rest ih =>
      intro htrace
      rcases htrace with ⟨mid, hedge, hrest⟩
      have hproj := multiPackedEdge_projects_to_payload hedge
      cases hnoise : eraseRevealNoise act with
      | none =>
          have hsame : payloadViewOfState src = payloadViewOfState mid := by
            simpa [hnoise] using hproj
          have hrest' := ih hrest
          simpa [graphTrace, eraseRevealTrace, hnoise, hsame] using hrest'
      | some act' =>
          have hedge' :
              observableGraphHasEdge finalPayloadGraph
                (payloadViewOfState src) act' (payloadViewOfState mid) := by
            simpa [hnoise] using hproj
          have hrest' := ih hrest
          have hstep :
              Exists fun next =>
                observableGraphHasEdge finalPayloadGraph
                  (payloadViewOfState src) act' next /\
                graphTrace finalPayloadGraph next
                  (eraseRevealTrace rest) (payloadViewOfState dst) := by
            exact Exists.intro (payloadViewOfState mid) (And.intro hedge' hrest')
          simpa [graphTrace, eraseRevealTrace, hnoise] using hstep

theorem multiPackedAcceptsTrace_projects_to_payload
    {src : MultiPackedState} {trace : Trace MultiPackedVisible} :
    graphAcceptsTrace multiPackedHostGraph src trace ->
    graphAcceptsTrace finalPayloadGraph
      (payloadViewOfState src) (eraseRevealTrace trace) := by
  intro htrace
  rcases htrace with ⟨dst, hgraph⟩
  exact Exists.intro (payloadViewOfState dst) (multiPackedTrace_projects_to_payload hgraph)

theorem finalPayloadGraph_accepts_branch_trace :
    graphAcceptsTrace finalPayloadGraph FinalPayloadState.entry payloadBranchTrace := by
  exact Exists.intro FinalPayloadState.halt
    (Exists.intro FinalPayloadState.branchTaken
      (And.intro
        (List.mem_cons_self _ _)
        (Exists.intro FinalPayloadState.halt
          (And.intro
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
            rfl))))

theorem finalPayloadGraph_accepts_fallthrough_trace :
    graphAcceptsTrace finalPayloadGraph FinalPayloadState.entry payloadFallthroughTrace := by
  exact Exists.intro FinalPayloadState.halt
    (Exists.intro FinalPayloadState.halt
      (And.intro
        (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
        rfl))

theorem multiPackedHostGraph_accepts_branch_trace :
    graphAcceptsTrace multiPackedHostGraph MultiPackedState.stubEntry
      (fullRevealPrefix ++ payloadBranchTrace) := by
  refine Exists.intro MultiPackedState.halt ?_
  refine Exists.intro MultiPackedState.stubWritten ?_
  refine And.intro ?_ ?_
  · exact List.mem_cons_self _ _
  · refine Exists.intro MultiPackedState.stage1OEP ?_
    refine And.intro ?_ ?_
    · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    · refine Exists.intro MultiPackedState.stage2Decoded ?_
      refine And.intro ?_ ?_
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      · refine Exists.intro MultiPackedState.finalOEP ?_
        refine And.intro ?_ ?_
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
        · refine Exists.intro MultiPackedState.payloadBranch ?_
          refine And.intro ?_ ?_
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_self _ _))))
          · refine Exists.intro MultiPackedState.halt ?_
            refine And.intro ?_ ?_
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_singleton_self _))))))
            · rfl

theorem multiPackedHostGraph_accepts_fallthrough_trace :
    graphAcceptsTrace multiPackedHostGraph MultiPackedState.stubEntry
      (fullRevealPrefix ++ payloadFallthroughTrace) := by
  refine Exists.intro MultiPackedState.halt ?_
  refine Exists.intro MultiPackedState.stubWritten ?_
  refine And.intro ?_ ?_
  · exact List.mem_cons_self _ _
  · refine Exists.intro MultiPackedState.stage1OEP ?_
    refine And.intro ?_ ?_
    · exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    · refine Exists.intro MultiPackedState.stage2Decoded ?_
      refine And.intro ?_ ?_
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      · refine Exists.intro MultiPackedState.finalOEP ?_
        refine And.intro ?_ ?_
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
        · refine Exists.intro MultiPackedState.halt ?_
          refine And.intro ?_ ?_
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
          · rfl

theorem quiescent_final_payload_recoverable
    {src : MultiPackedState} {trace : Trace MultiPackedVisible} :
    imageStageOf src = MultiImageStage.quiescent ->
    graphAcceptsTrace multiPackedHostGraph src trace ->
    graphAcceptsTrace finalPayloadGraph
      (payloadViewOfState src) (eraseRevealTrace trace) := by
  intro _ htrace
  exact multiPackedAcceptsTrace_projects_to_payload htrace

theorem multistage_recoverability_after_full_reveal
    {trace : Trace MultiPackedVisible} :
    graphAcceptsTrace multiPackedHostGraph MultiPackedState.stubEntry (fullRevealPrefix ++ trace) ->
    graphAcceptsTrace finalPayloadGraph FinalPayloadState.entry (eraseRevealTrace trace) := by
  intro htrace
  simpa [fullRevealPrefix, firstRevealPrefix, secondRevealPrefix, eraseRevealTrace] using
    multiPackedAcceptsTrace_projects_to_payload
      (src := MultiPackedState.stubEntry)
      (trace := fullRevealPrefix ++ trace)
      htrace

theorem multistage_branch_trace_exact :
    graphAcceptsTrace multiPackedHostGraph MultiPackedState.stubEntry
      (fullRevealPrefix ++ payloadBranchTrace) <->
    graphAcceptsTrace finalPayloadGraph FinalPayloadState.entry payloadBranchTrace := by
  constructor
  · intro htrace
    simpa [erase_multistage_payloadBranchTrace] using
      multistage_recoverability_after_full_reveal
        (trace := payloadBranchTrace)
        htrace
  · intro _
    exact multiPackedHostGraph_accepts_branch_trace

theorem multistage_fallthrough_trace_exact :
    graphAcceptsTrace multiPackedHostGraph MultiPackedState.stubEntry
      (fullRevealPrefix ++ payloadFallthroughTrace) <->
    graphAcceptsTrace finalPayloadGraph FinalPayloadState.entry payloadFallthroughTrace := by
  constructor
  · intro htrace
    simpa [erase_multistage_payloadFallthroughTrace] using
      multistage_recoverability_after_full_reveal
        (trace := payloadFallthroughTrace)
        htrace
  · intro _
    exact multiPackedHostGraph_accepts_fallthrough_trace

end ObfuscationMath.Applied.Packing.MultiStageUnpacker
