import ObfuscationMath.Theorems.ObservableMinimizationFixedPoint
import ObfuscationMath.Theorems.ObservableMinimizationCoarsest
import ObfuscationMath.Theorems.ObservableMinimizationCorrectness
import ObfuscationMath.Theorems.ObservableTraceQuotient
import ObfuscationMath.Theorems.ObservableQuotientIsomorphism
import ObfuscationMath.Theorems.ObservableQuotientFactor
import ObfuscationMath.Theorems.ObservableQuotientUniversal

namespace ObfuscationMath.Examples.AlgorithmicMinimizationToy

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableBisimulationTrace
open ObfuscationMath.Theorems.ObservableMinimizationFixedPoint
open ObfuscationMath.Theorems.ObservableMinimizationCoarsest
open ObfuscationMath.Theorems.ObservableMinimizationCorrectness
open ObfuscationMath.Theorems.ObservableTraceQuotient
open ObfuscationMath.Theorems.ObservableQuotientIsomorphism
open ObfuscationMath.Theorems.ObservableQuotientFactor
open ObfuscationMath.Theorems.ObservableQuotientUniversal

inductive ToyVisible where
  | emit
deriving DecidableEq, Repr

inductive ToyState where
  | left
  | right
  | done
deriving DecidableEq, Repr

def toyGraph : ObservableGraph ToyState ToyVisible :=
  [ (ToyState.left, (ToyVisible.emit, ToyState.done))
  , (ToyState.right, (ToyVisible.emit, ToyState.done))
  ]

def toyFiniteGraph : FiniteObservableGraph ToyState ToyVisible where
  graph := toyGraph
  nodes := [ToyState.left, ToyState.right, ToyState.done]
  node_mem := by
    intro s
    cases s with
    | left =>
        exact List.mem_cons_self _ _
    | right =>
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    | done =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

def toyCandidate : ObservablePartition toyFiniteGraph :=
  iterateRefinement 2 (oneClassPartition toyFiniteGraph)

noncomputable instance : DecidableEq toyCandidate.Class :=
  Classical.typeDecidableEq _

theorem toyCandidate_stable : StablePartition toyCandidate := by
  intro s1 s2 h
  cases s1 <;> cases s2 <;>
    simp [toyCandidate, iterateRefinement, refinePartition, oneClassPartition,
      partitionSignature, graphSuccessors, toyGraph] at h ⊢

theorem toyMinimizationCandidate_stable :
    StablePartition (minimizationCandidate toyFiniteGraph) := by
  intro s1 s2 h
  cases s1 <;> cases s2 <;>
    simp [minimizationCandidate, toyFiniteGraph, iterateRefinement, refinePartition,
      oneClassPartition, partitionSignature, graphSuccessors, toyGraph] at h ⊢

noncomputable instance : DecidableEq (minimizationCandidate toyFiniteGraph).Class :=
  Classical.typeDecidableEq _

def toyCandidateQuotient : ObservableGraphQuotient toyGraph :=
  quotientOfStablePartition toyCandidate toyCandidate_stable

noncomputable instance : DecidableEq toyCandidateQuotient.Class := by
  change DecidableEq toyCandidate.Class
  infer_instance

noncomputable def toyCandidateGraph : ObservableGraph toyCandidateQuotient.Class ToyVisible :=
  stablePartitionGraph toyCandidate toyCandidate_stable

example :
    traceEquivalentUnder toyGraph toyCandidateGraph
      ToyState.left (toyCandidateQuotient.classOf ToyState.left) := by
  simpa [toyCandidateGraph, toyCandidateQuotient, stablePartitionGraph, stablePartitionQuotient] using
    stable_partition_yields_trace_preserving_quotient
      (p := toyCandidate)
      (hstable := toyCandidate_stable)
      ToyState.left

example :
    graphAcceptsTrace toyGraph ToyState.left [ToyVisible.emit] <->
      graphAcceptsTrace toyCandidateGraph
        (toyCandidateQuotient.classOf ToyState.left) [ToyVisible.emit] := by
  simpa [toyCandidateGraph, toyCandidateQuotient, stablePartitionGraph, stablePartitionQuotient] using
    stable_partition_preserves_trace_membership
      (p := toyCandidate)
      (hstable := toyCandidate_stable)
      (src := ToyState.left)
      (trace := [ToyVisible.emit])

example :
    SamePartitionRelation toyCandidate (iterateRefinement 4 toyCandidate) := by
  exact iterateRefinement_sameRelation_of_stable (n := 4) toyCandidate_stable

example :
    StablePartition (iterateRefinement 4 toyCandidate) := by
  exact iterateRefinement_stable_of_stable (n := 4) toyCandidate_stable

example :
    StablePartition (minimizationCandidate toyFiniteGraph) := by
  exact toyMinimizationCandidate_stable

example :
    CoarsestStablePartition (minimizationCandidate toyFiniteGraph) := by
  simpa [toyCandidate, minimizationCandidate, toyFiniteGraph, iterateRefinement] using
    minimizationCandidate_coarsest_if_stable toyFiniteGraph
      toyMinimizationCandidate_stable

example :
    SamePartitionRelation toyCandidate (minimizationCandidate toyFiniteGraph) := by
  simpa [toyCandidate, minimizationCandidate, toyFiniteGraph, iterateRefinement] using
    iterateRefinement_sameRelation_of_stable (n := 1) toyCandidate_stable

example :
    stateTraceEquivalent toyGraph ToyState.left ToyState.right := by
  have hclass : toyCandidate.classOf ToyState.left = toyCandidate.classOf ToyState.right := by
    simp [toyCandidate, iterateRefinement, refinePartition, oneClassPartition,
      partitionSignature, graphSuccessors, toyGraph]
  exact stable_partition_sameClass_implies_traceEquivalent toyCandidate toyCandidate_stable hclass

noncomputable example :
    RealizedStableGraphIsomorphism
      toyCandidate
      (minimizationCandidate toyFiniteGraph)
      toyCandidate_stable
      toyMinimizationCandidate_stable := by
  exact same_relation_stable_partitions_are_isomorphic
    toyCandidate_stable
    toyMinimizationCandidate_stable
    (by
      simpa [toyCandidate, minimizationCandidate, toyFiniteGraph, iterateRefinement] using
        iterateRefinement_sameRelation_of_stable (n := 1) toyCandidate_stable)

noncomputable example :
    RealizedStableGraphHomomorphism
      (minimizationCandidate toyFiniteGraph)
      toyCandidate
      toyMinimizationCandidate_stable
      toyCandidate_stable := by
  exact stable_partition_factors_through_minimizationCandidate
    toyFiniteGraph
    toyMinimizationCandidate_stable
    toyCandidate_stable

noncomputable example :
    TerminalStableQuotient (minimizationCandidate toyFiniteGraph) := by
  exact minimizationCandidate_is_terminal_if_stable
    toyFiniteGraph
    toyMinimizationCandidate_stable

end ObfuscationMath.Examples.AlgorithmicMinimizationToy
