import ObfuscationMath.Theorems.ObservableMinimizationFixedPoint
import ObfuscationMath.Theorems.ObservableMinimizationCorrectness

namespace ObfuscationMath.Applied.VM.DispatcherPracticalQuotient

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableMinimizationFixedPoint
open ObfuscationMath.Theorems.ObservableMinimizationCorrectness

inductive VMVisible where
  | loadHandler
  | pushLit
  | dispatch
  | jumpZero
  | add
deriving DecidableEq, Repr

inductive VMState where
  | entryZeroClean
  | entryZeroDirty
  | entryNonzeroClean
  | entryNonzeroDirty
  | pushZeroHandler
  | pushNonzeroHandler
  | branchZeroDispatch
  | branchNonzeroDispatch
  | jumpZeroHandler
  | addHandler
  | halt
deriving DecidableEq, Repr

inductive VMPhase where
  | entryDispatch
  | pushHandler
  | branchDispatch
  | jumpHandler
  | addHandler
  | halt
deriving DecidableEq, Repr

inductive StackShape where
  | empty
  | one
  | done
deriving DecidableEq, Repr

inductive BranchSummary where
  | zero
  | nonzero
  | neutral
deriving DecidableEq, Repr

def vmGraph : ObservableGraph VMState VMVisible :=
  [ (VMState.entryZeroClean, (VMVisible.loadHandler, VMState.pushZeroHandler))
  , (VMState.entryZeroDirty, (VMVisible.loadHandler, VMState.pushZeroHandler))
  , (VMState.entryNonzeroClean, (VMVisible.loadHandler, VMState.pushNonzeroHandler))
  , (VMState.entryNonzeroDirty, (VMVisible.loadHandler, VMState.pushNonzeroHandler))
  , (VMState.pushZeroHandler, (VMVisible.pushLit, VMState.branchZeroDispatch))
  , (VMState.pushNonzeroHandler, (VMVisible.pushLit, VMState.branchNonzeroDispatch))
  , (VMState.branchZeroDispatch, (VMVisible.dispatch, VMState.jumpZeroHandler))
  , (VMState.branchNonzeroDispatch, (VMVisible.dispatch, VMState.addHandler))
  , (VMState.jumpZeroHandler, (VMVisible.jumpZero, VMState.halt))
  , (VMState.addHandler, (VMVisible.add, VMState.halt))
  ]

def vmFiniteGraph : FiniteObservableGraph VMState VMVisible where
  graph := vmGraph
  nodes :=
    [ VMState.entryZeroClean
    , VMState.entryZeroDirty
    , VMState.entryNonzeroClean
    , VMState.entryNonzeroDirty
    , VMState.pushZeroHandler
    , VMState.pushNonzeroHandler
    , VMState.branchZeroDispatch
    , VMState.branchNonzeroDispatch
    , VMState.jumpZeroHandler
    , VMState.addHandler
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
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    | pushZeroHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
    | pushNonzeroHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
    | branchZeroDispatch =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))
    | branchNonzeroDispatch =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))))
    | jumpZeroHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))))
    | addHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))))))
    | halt =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))))))

def statePhase : VMState -> VMPhase
  | VMState.entryZeroClean => VMPhase.entryDispatch
  | VMState.entryZeroDirty => VMPhase.entryDispatch
  | VMState.entryNonzeroClean => VMPhase.entryDispatch
  | VMState.entryNonzeroDirty => VMPhase.entryDispatch
  | VMState.pushZeroHandler => VMPhase.pushHandler
  | VMState.pushNonzeroHandler => VMPhase.pushHandler
  | VMState.branchZeroDispatch => VMPhase.branchDispatch
  | VMState.branchNonzeroDispatch => VMPhase.branchDispatch
  | VMState.jumpZeroHandler => VMPhase.jumpHandler
  | VMState.addHandler => VMPhase.addHandler
  | VMState.halt => VMPhase.halt

def stateShape : VMState -> StackShape
  | VMState.entryZeroClean => StackShape.empty
  | VMState.entryZeroDirty => StackShape.empty
  | VMState.entryNonzeroClean => StackShape.empty
  | VMState.entryNonzeroDirty => StackShape.empty
  | VMState.pushZeroHandler => StackShape.empty
  | VMState.pushNonzeroHandler => StackShape.empty
  | VMState.branchZeroDispatch => StackShape.one
  | VMState.branchNonzeroDispatch => StackShape.one
  | VMState.jumpZeroHandler => StackShape.one
  | VMState.addHandler => StackShape.one
  | VMState.halt => StackShape.done

def latentBranch : VMState -> BranchSummary
  | VMState.entryZeroClean => BranchSummary.zero
  | VMState.entryZeroDirty => BranchSummary.zero
  | VMState.entryNonzeroClean => BranchSummary.nonzero
  | VMState.entryNonzeroDirty => BranchSummary.nonzero
  | VMState.pushZeroHandler => BranchSummary.zero
  | VMState.pushNonzeroHandler => BranchSummary.nonzero
  | VMState.branchZeroDispatch => BranchSummary.zero
  | VMState.branchNonzeroDispatch => BranchSummary.nonzero
  | VMState.jumpZeroHandler => BranchSummary.zero
  | VMState.addHandler => BranchSummary.nonzero
  | VMState.halt => BranchSummary.neutral

def weakKeyOf (s : VMState) : Prod VMPhase StackShape :=
  (statePhase s, stateShape s)

def practicalKeyOf (s : VMState) : Prod VMPhase (Prod StackShape BranchSummary) :=
  (statePhase s, (stateShape s, latentBranch s))

def weakCandidate : ObservablePartition vmFiniteGraph where
  Class := Prod VMPhase StackShape
  classOf := weakKeyOf

def oneRoundCandidate : ObservablePartition vmFiniteGraph :=
  refinePartition weakCandidate

def twoRoundCandidate : ObservablePartition vmFiniteGraph :=
  iterateRefinement 2 weakCandidate

def threeRoundCandidate : ObservablePartition vmFiniteGraph :=
  iterateRefinement 3 weakCandidate

def practicalCandidate : ObservablePartition vmFiniteGraph where
  Class := Prod VMPhase (Prod StackShape BranchSummary)
  classOf := practicalKeyOf

instance : DecidableEq practicalCandidate.Class := by
  change DecidableEq (Prod VMPhase (Prod StackShape BranchSummary))
  infer_instance

theorem weakCandidate_not_stable : Not (StablePartition weakCandidate) := by
  intro hstable
  have hclass :
      weakCandidate.classOf VMState.branchZeroDispatch =
        weakCandidate.classOf VMState.branchNonzeroDispatch := by
    simp [weakCandidate, weakKeyOf, statePhase, stateShape]
  have hsig := hstable hclass
  simp [weakCandidate, weakKeyOf, statePhase, stateShape, partitionSignature,
    graphSuccessors, vmGraph] at hsig

theorem oneRoundCandidate_entry_merge :
    oneRoundCandidate.classOf VMState.entryZeroClean =
      oneRoundCandidate.classOf VMState.entryNonzeroClean := by
  simp [oneRoundCandidate, refinePartition, weakCandidate, weakKeyOf, statePhase, stateShape,
    partitionSignature, graphSuccessors, vmGraph]

theorem oneRoundCandidate_not_stable : Not (StablePartition oneRoundCandidate) := by
  intro hstable
  have hclass :
      oneRoundCandidate.classOf VMState.pushZeroHandler =
        oneRoundCandidate.classOf VMState.pushNonzeroHandler := by
    simp [oneRoundCandidate, refinePartition, weakCandidate, weakKeyOf, statePhase, stateShape,
      partitionSignature, graphSuccessors, vmGraph]
  have hsig := hstable hclass
  simp [oneRoundCandidate, refinePartition, weakCandidate, weakKeyOf, statePhase, stateShape,
    partitionSignature, graphSuccessors, vmGraph] at hsig

theorem twoRoundCandidate_entry_merge :
    twoRoundCandidate.classOf VMState.entryZeroClean =
      twoRoundCandidate.classOf VMState.entryNonzeroClean := by
  simp [twoRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
    statePhase, stateShape, partitionSignature, graphSuccessors, vmGraph]

theorem twoRoundCandidate_push_split :
    Not (twoRoundCandidate.classOf VMState.pushZeroHandler =
      twoRoundCandidate.classOf VMState.pushNonzeroHandler) := by
  simp [twoRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
    statePhase, stateShape, partitionSignature, graphSuccessors, vmGraph]

theorem twoRoundCandidate_not_stable : Not (StablePartition twoRoundCandidate) := by
  intro hstable
  have hclass :
      twoRoundCandidate.classOf VMState.entryZeroClean =
        twoRoundCandidate.classOf VMState.entryNonzeroClean := twoRoundCandidate_entry_merge
  have hsig := hstable hclass
  have hpush :
      twoRoundCandidate.classOf VMState.pushZeroHandler =
        twoRoundCandidate.classOf VMState.pushNonzeroHandler := by
    have hlist :
        [(VMVisible.loadHandler, twoRoundCandidate.classOf VMState.pushZeroHandler)] =
          [(VMVisible.loadHandler, twoRoundCandidate.classOf VMState.pushNonzeroHandler)] := by
      have hlist' := hsig
      simp [twoRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
        statePhase, stateShape, partitionSignature, graphSuccessors, vmGraph] at hlist'
    have hhead :
        (VMVisible.loadHandler, twoRoundCandidate.classOf VMState.pushZeroHandler) =
          (VMVisible.loadHandler, twoRoundCandidate.classOf VMState.pushNonzeroHandler) :=
      (List.cons.inj hlist).1
    exact (Prod.mk.inj hhead).2
  exact twoRoundCandidate_push_split hpush

theorem practicalCandidate_stable : StablePartition practicalCandidate := by
  intro s1 s2 h
  cases s1 <;> cases s2 <;>
    simp [practicalCandidate, practicalKeyOf, statePhase, stateShape, latentBranch,
      partitionSignature, graphSuccessors, vmGraph] at h <;>
    simp [practicalCandidate, practicalKeyOf, statePhase, stateShape, latentBranch,
      partitionSignature, graphSuccessors, vmGraph]

theorem threeRoundCandidate_entryZero_noise_merge :
    threeRoundCandidate.classOf VMState.entryZeroClean =
      threeRoundCandidate.classOf VMState.entryZeroDirty := by
  simp [threeRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
    statePhase, stateShape, partitionSignature, graphSuccessors, vmGraph]

theorem threeRoundCandidate_entryNonzero_noise_merge :
    threeRoundCandidate.classOf VMState.entryNonzeroClean =
      threeRoundCandidate.classOf VMState.entryNonzeroDirty := by
  simp [threeRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
    statePhase, stateShape, partitionSignature, graphSuccessors, vmGraph]

theorem threeRoundCandidate_entry_split :
    Not (threeRoundCandidate.classOf VMState.entryZeroClean =
      threeRoundCandidate.classOf VMState.entryNonzeroClean) := by
  simp [threeRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
    statePhase, stateShape, partitionSignature, graphSuccessors, vmGraph]

theorem threeRoundCandidate_push_split :
    Not (threeRoundCandidate.classOf VMState.pushZeroHandler =
      threeRoundCandidate.classOf VMState.pushNonzeroHandler) := by
  simp [threeRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
    statePhase, stateShape, partitionSignature, graphSuccessors, vmGraph]

theorem threeRoundCandidate_branch_split :
    Not (threeRoundCandidate.classOf VMState.branchZeroDispatch =
      threeRoundCandidate.classOf VMState.branchNonzeroDispatch) := by
  simp [threeRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
    statePhase, stateShape, partitionSignature, graphSuccessors, vmGraph]

def practicalCandidateQuotient : ObservableGraphQuotient vmGraph :=
  quotientOfStablePartition practicalCandidate practicalCandidate_stable

def practicalCandidateGraph : ObservableGraph practicalCandidate.Class VMVisible :=
  stablePartitionGraph practicalCandidate practicalCandidate_stable

theorem entryZero_accepts_jump_trace :
    graphAcceptsTrace vmGraph VMState.entryZeroClean
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.jumpZero] := by
  refine Exists.intro VMState.halt ?_
  refine Exists.intro VMState.pushZeroHandler ?_
  constructor
  · change List.Mem (VMState.entryZeroClean, (VMVisible.loadHandler, VMState.pushZeroHandler)) vmGraph
    exact List.mem_cons_self _ _
  · refine Exists.intro VMState.branchZeroDispatch ?_
    constructor
    · change List.Mem (VMState.pushZeroHandler, (VMVisible.pushLit, VMState.branchZeroDispatch)) vmGraph
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
    · refine Exists.intro VMState.jumpZeroHandler ?_
      constructor
      · change List.Mem (VMState.branchZeroDispatch, (VMVisible.dispatch, VMState.jumpZeroHandler)) vmGraph
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_self _ _))))))
      · refine Exists.intro VMState.halt ?_
        constructor
        · change List.Mem (VMState.jumpZeroHandler, (VMVisible.jumpZero, VMState.halt)) vmGraph
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))))
        · rfl

theorem entryNonzero_accepts_add_trace :
    graphAcceptsTrace vmGraph VMState.entryNonzeroClean
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.add] := by
  refine Exists.intro VMState.halt ?_
  refine Exists.intro VMState.pushNonzeroHandler ?_
  constructor
  · change List.Mem (VMState.entryNonzeroClean, (VMVisible.loadHandler, VMState.pushNonzeroHandler)) vmGraph
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
  · refine Exists.intro VMState.branchNonzeroDispatch ?_
    constructor
    · change List.Mem (VMState.pushNonzeroHandler, (VMVisible.pushLit, VMState.branchNonzeroDispatch)) vmGraph
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
    · refine Exists.intro VMState.addHandler ?_
      constructor
      · change List.Mem (VMState.branchNonzeroDispatch, (VMVisible.dispatch, VMState.addHandler)) vmGraph
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))))
      · refine Exists.intro VMState.halt ?_
        constructor
        · change List.Mem (VMState.addHandler, (VMVisible.add, VMState.halt)) vmGraph
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))))))
        · rfl

theorem practicalCandidate_preserves_jump_trace :
    graphAcceptsTrace vmGraph VMState.entryZeroClean
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.jumpZero] <->
      graphAcceptsTrace practicalCandidateGraph
        (practicalCandidateQuotient.classOf VMState.entryZeroClean)
        [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.jumpZero] := by
  simpa [practicalCandidateGraph, practicalCandidateQuotient, stablePartitionGraph,
    stablePartitionQuotient] using
    stable_partition_preserves_trace_membership
      (p := practicalCandidate)
      (hstable := practicalCandidate_stable)
      (src := VMState.entryZeroClean)
      (trace := [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.jumpZero])

theorem practicalCandidate_preserves_add_trace :
    graphAcceptsTrace vmGraph VMState.entryNonzeroClean
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.add] <->
      graphAcceptsTrace practicalCandidateGraph
        (practicalCandidateQuotient.classOf VMState.entryNonzeroClean)
        [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.add] := by
  simpa [practicalCandidateGraph, practicalCandidateQuotient, stablePartitionGraph,
    stablePartitionQuotient] using
    stable_partition_preserves_trace_membership
      (p := practicalCandidate)
      (hstable := practicalCandidate_stable)
      (src := VMState.entryNonzeroClean)
      (trace := [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.add])

theorem practicalCandidateGraph_accepts_jump_trace :
    graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryZeroClean)
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.jumpZero] := by
  exact practicalCandidate_preserves_jump_trace.mp entryZero_accepts_jump_trace

theorem practicalCandidateGraph_accepts_add_trace :
    graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryNonzeroClean)
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.add] := by
  exact practicalCandidate_preserves_add_trace.mp entryNonzero_accepts_add_trace

end ObfuscationMath.Applied.VM.DispatcherPracticalQuotient
