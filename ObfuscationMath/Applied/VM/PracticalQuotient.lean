import ObfuscationMath.Theorems.ObservableMinimizationFixedPoint
import ObfuscationMath.Theorems.ObservableMinimizationCorrectness

namespace ObfuscationMath.Applied.VM.PracticalQuotient

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableMinimizationFixedPoint
open ObfuscationMath.Theorems.ObservableMinimizationCorrectness

inductive VMVisible where
  | push
  | jumpZero
  | fallthrough
  | add
deriving DecidableEq, Repr

inductive VMState where
  | entryZeroClean
  | entryZeroDirty
  | entryNonzeroClean
  | entryNonzeroDirty
  | branchZero
  | branchNonzero
  | addState
  | halt
deriving DecidableEq, Repr

inductive VMRole where
  | entry
  | branch
  | add
  | halt
deriving DecidableEq, Repr

inductive BranchSummary where
  | zero
  | nonzero
  | neutral
deriving DecidableEq, Repr

def vmGraph : ObservableGraph VMState VMVisible :=
  [ (VMState.entryZeroClean, (VMVisible.push, VMState.branchZero))
  , (VMState.entryZeroDirty, (VMVisible.push, VMState.branchZero))
  , (VMState.entryNonzeroClean, (VMVisible.push, VMState.branchNonzero))
  , (VMState.entryNonzeroDirty, (VMVisible.push, VMState.branchNonzero))
  , (VMState.branchZero, (VMVisible.jumpZero, VMState.halt))
  , (VMState.branchNonzero, (VMVisible.fallthrough, VMState.addState))
  , (VMState.addState, (VMVisible.add, VMState.halt))
  ]

def vmFiniteGraph : FiniteObservableGraph VMState VMVisible where
  graph := vmGraph
  nodes :=
    [ VMState.entryZeroClean
    , VMState.entryZeroDirty
    , VMState.entryNonzeroClean
    , VMState.entryNonzeroDirty
    , VMState.branchZero
    , VMState.branchNonzero
    , VMState.addState
    , VMState.halt
    ]
  node_mem := by
    intro s
    cases s with
    | entryZeroClean =>
        exact List.mem_cons_self _ _
    | entryZeroDirty =>
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    | entryNonzeroClean =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    | entryNonzeroDirty =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    | branchZero =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
    | branchNonzero =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
    | addState =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))
    | halt =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))))

def stateRole : VMState -> VMRole
  | VMState.entryZeroClean => VMRole.entry
  | VMState.entryZeroDirty => VMRole.entry
  | VMState.entryNonzeroClean => VMRole.entry
  | VMState.entryNonzeroDirty => VMRole.entry
  | VMState.branchZero => VMRole.branch
  | VMState.branchNonzero => VMRole.branch
  | VMState.addState => VMRole.add
  | VMState.halt => VMRole.halt

def latentBranch : VMState -> BranchSummary
  | VMState.entryZeroClean => BranchSummary.zero
  | VMState.entryZeroDirty => BranchSummary.zero
  | VMState.entryNonzeroClean => BranchSummary.nonzero
  | VMState.entryNonzeroDirty => BranchSummary.nonzero
  | VMState.branchZero => BranchSummary.zero
  | VMState.branchNonzero => BranchSummary.nonzero
  | VMState.addState => BranchSummary.neutral
  | VMState.halt => BranchSummary.neutral

def weakKeyOf (s : VMState) : VMRole :=
  stateRole s

def practicalKeyOf (s : VMState) : Prod VMRole BranchSummary :=
  (stateRole s, latentBranch s)

def weakCandidate : ObservablePartition vmFiniteGraph where
  Class := VMRole
  classOf := weakKeyOf

def oneRoundCandidate : ObservablePartition vmFiniteGraph :=
  refinePartition weakCandidate

def twoRoundCandidate : ObservablePartition vmFiniteGraph :=
  iterateRefinement 2 weakCandidate

def practicalCandidate : ObservablePartition vmFiniteGraph where
  Class := Prod VMRole BranchSummary
  classOf := practicalKeyOf

instance : DecidableEq practicalCandidate.Class := by
  change DecidableEq (Prod VMRole BranchSummary)
  infer_instance

theorem weakCandidate_not_stable : Not (StablePartition weakCandidate) := by
  intro hstable
  have hclass :
      weakCandidate.classOf VMState.branchZero =
        weakCandidate.classOf VMState.branchNonzero := by
    simp [weakCandidate, weakKeyOf, stateRole]
  have hsig := hstable hclass
  simp [weakCandidate, weakKeyOf, stateRole, partitionSignature, graphSuccessors, vmGraph] at hsig

theorem oneRoundCandidate_not_stable : Not (StablePartition oneRoundCandidate) := by
  intro hstable
  have hclass :
      oneRoundCandidate.classOf VMState.entryZeroClean =
        oneRoundCandidate.classOf VMState.entryNonzeroClean := by
    simp [oneRoundCandidate, refinePartition, weakCandidate, weakKeyOf, stateRole,
      partitionSignature, graphSuccessors, vmGraph]
  have hsig := hstable hclass
  simp [oneRoundCandidate, refinePartition, weakCandidate, weakKeyOf, stateRole,
    partitionSignature, graphSuccessors, vmGraph] at hsig

theorem practicalCandidate_stable : StablePartition practicalCandidate := by
  intro s1 s2 h
  cases s1 <;> cases s2 <;>
    simp [practicalCandidate, practicalKeyOf, stateRole, latentBranch, partitionSignature,
      graphSuccessors, vmGraph] at h <;>
    simp [practicalCandidate, practicalKeyOf, stateRole, latentBranch, partitionSignature,
      graphSuccessors, vmGraph]

theorem twoRoundCandidate_stable : StablePartition twoRoundCandidate := by
  intro s1 s2 h
  cases s1 <;> cases s2 <;>
    simp [twoRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
      stateRole, partitionSignature, graphSuccessors, vmGraph] at h <;>
    simp [twoRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
      stateRole, partitionSignature, graphSuccessors, vmGraph]

theorem twoRoundCandidate_sameRelation_practical :
    SamePartitionRelation twoRoundCandidate practicalCandidate := by
  intro s1 s2
  cases s1 <;> cases s2 <;>
    simp [twoRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
      practicalCandidate, practicalKeyOf, stateRole, latentBranch, partitionSignature,
      graphSuccessors, vmGraph]

def practicalCandidateQuotient : ObservableGraphQuotient vmGraph :=
  quotientOfStablePartition practicalCandidate practicalCandidate_stable

def practicalCandidateGraph : ObservableGraph practicalCandidate.Class VMVisible :=
  stablePartitionGraph practicalCandidate practicalCandidate_stable

theorem entryZero_accepts_jumpZero_trace :
    graphAcceptsTrace vmGraph VMState.entryZeroClean [VMVisible.push, VMVisible.jumpZero] := by
  refine Exists.intro VMState.halt ?_
  refine Exists.intro VMState.branchZero ?_
  constructor
  · change List.Mem (VMState.entryZeroClean, (VMVisible.push, VMState.branchZero)) vmGraph
    exact List.mem_cons_self _ _
  · refine Exists.intro VMState.halt ?_
    constructor
    · change List.Mem (VMState.branchZero, (VMVisible.jumpZero, VMState.halt)) vmGraph
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
    · rfl

theorem entryNonzero_accepts_fallthrough_trace :
    graphAcceptsTrace vmGraph VMState.entryNonzeroClean
      [VMVisible.push, VMVisible.fallthrough, VMVisible.add] := by
  refine Exists.intro VMState.halt ?_
  refine Exists.intro VMState.branchNonzero ?_
  constructor
  · change List.Mem (VMState.entryNonzeroClean, (VMVisible.push, VMState.branchNonzero)) vmGraph
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
  · refine Exists.intro VMState.addState ?_
    constructor
    · change List.Mem (VMState.branchNonzero, (VMVisible.fallthrough, VMState.addState)) vmGraph
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
    · refine Exists.intro VMState.halt ?_
      constructor
      · change List.Mem (VMState.addState, (VMVisible.add, VMState.halt)) vmGraph
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_self _ _))))))
      · rfl

theorem practicalCandidate_preserves_jumpZero_trace :
    graphAcceptsTrace vmGraph VMState.entryZeroClean [VMVisible.push, VMVisible.jumpZero] <->
      graphAcceptsTrace practicalCandidateGraph
        (practicalCandidateQuotient.classOf VMState.entryZeroClean)
        [VMVisible.push, VMVisible.jumpZero] := by
  simpa [practicalCandidateGraph, practicalCandidateQuotient, stablePartitionGraph,
    stablePartitionQuotient] using
    stable_partition_preserves_trace_membership
      (p := practicalCandidate)
      (hstable := practicalCandidate_stable)
      (src := VMState.entryZeroClean)
      (trace := [VMVisible.push, VMVisible.jumpZero])

theorem practicalCandidate_preserves_fallthrough_trace :
    graphAcceptsTrace vmGraph VMState.entryNonzeroClean
      [VMVisible.push, VMVisible.fallthrough, VMVisible.add] <->
      graphAcceptsTrace practicalCandidateGraph
        (practicalCandidateQuotient.classOf VMState.entryNonzeroClean)
        [VMVisible.push, VMVisible.fallthrough, VMVisible.add] := by
  simpa [practicalCandidateGraph, practicalCandidateQuotient, stablePartitionGraph,
    stablePartitionQuotient] using
    stable_partition_preserves_trace_membership
      (p := practicalCandidate)
      (hstable := practicalCandidate_stable)
      (src := VMState.entryNonzeroClean)
      (trace := [VMVisible.push, VMVisible.fallthrough, VMVisible.add])

theorem practicalCandidateGraph_accepts_jumpZero_trace :
    graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryZeroClean)
      [VMVisible.push, VMVisible.jumpZero] := by
  exact practicalCandidate_preserves_jumpZero_trace.mp entryZero_accepts_jumpZero_trace

theorem practicalCandidateGraph_accepts_fallthrough_trace :
    graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryNonzeroClean)
      [VMVisible.push, VMVisible.fallthrough, VMVisible.add] := by
  exact practicalCandidate_preserves_fallthrough_trace.mp
    entryNonzero_accepts_fallthrough_trace

end ObfuscationMath.Applied.VM.PracticalQuotient
