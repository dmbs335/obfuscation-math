import ObfuscationMath.Core.ObservableMinimization
import ObfuscationMath.Theorems.ObservableQuotientMinimization

namespace ObfuscationMath.Theorems.ObservableMinimizationCorrectness

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableBisimulation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableBisimulationTrace
open ObfuscationMath.Theorems.ObservableQuotientMinimization

def quotientOfStablePartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (hstable : StablePartition p) : ObservableGraphQuotient fg.graph where
  Class := p.Class
  classOf := p.classOf
  classes := partitionClasses p
  class_mem := partitionClass_mem p
  representatives := fg.nodes
  covers_class := by
    intro q hq
    rcases hq with ⟨s, hs⟩
    exact ⟨s, fg.node_mem s, hs⟩
  edge_class_faithful := by
    intro s1 s2 h edge
    change List.Mem edge (partitionSignature p s1) <-> List.Mem edge (partitionSignature p s2)
    rw [hstable h]

abbrev stablePartitionWitness
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (hstable : StablePartition p) : StablePartition p :=
  fun {_ _} => hstable

abbrev stablePartitionQuotient
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (hstable : StablePartition p) : ObservableGraphQuotient fg.graph :=
  quotientOfStablePartition p (stablePartitionWitness p hstable)

instance stablePartitionQuotientDecidableEq
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (hstable : StablePartition p)
    [DecidableEq p.Class] :
    DecidableEq (stablePartitionQuotient p hstable).Class := by
  change DecidableEq p.Class
  infer_instance

def stablePartitionGraph
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (hstable : StablePartition p)
    [DecidableEq p.Class] :
    ObservableGraph (stablePartitionQuotient p hstable).Class vis :=
  @quotientGraph _ _ _ _ _ (stablePartitionQuotient p hstable)
    (stablePartitionQuotientDecidableEq p hstable)

theorem stable_partition_yields_trace_preserving_quotient
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (hstable : StablePartition p)
    [DecidableEq p.Class]
    (src : alpha) :
    traceEquivalentUnder fg.graph
      (stablePartitionGraph p hstable)
      src
      ((stablePartitionQuotient p hstable).classOf src) := by
  exact
    @quotient_map_preserves_trace_language alpha vis _ _ fg.graph
      (stablePartitionQuotient p hstable)
      (stablePartitionQuotientDecidableEq p hstable)
      src

theorem stable_partition_preserves_trace_membership
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (hstable : StablePartition p)
    [DecidableEq p.Class]
    (src : alpha)
    (trace : Trace vis) :
    graphAcceptsTrace fg.graph src trace <->
      graphAcceptsTrace (stablePartitionGraph p hstable)
        ((stablePartitionQuotient p hstable).classOf src) trace := by
  exact
    @quotient_map_preserves_trace_membership alpha vis _ _ fg.graph
      (stablePartitionQuotient p hstable)
      (stablePartitionQuotientDecidableEq p hstable)
      src
      trace

theorem minimization_candidate_preserves_trace_if_stable
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis)
    [DecidableEq (minimizationCandidate fg).Class]
    (hstable : StablePartition (minimizationCandidate fg))
    (src : alpha) :
    traceEquivalentUnder fg.graph
      (stablePartitionGraph (minimizationCandidate fg) hstable)
      src
      ((stablePartitionQuotient (minimizationCandidate fg) hstable).classOf src) := by
  exact stable_partition_yields_trace_preserving_quotient
    (p := minimizationCandidate fg)
    (hstable := hstable)
    src

end ObfuscationMath.Theorems.ObservableMinimizationCorrectness
