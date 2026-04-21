import ObfuscationMath.Theorems.ObservableQuotientUniversal
import ObfuscationMath.Theorems.ObservableQuotientIsomorphism

namespace ObfuscationMath.Theorems.ObservableTraceQuotientWitness

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableQuotientFactor
open ObfuscationMath.Theorems.ObservableTraceQuotient
open ObfuscationMath.Theorems.ObservableQuotientUniversal
open ObfuscationMath.Theorems.ObservableQuotientIsomorphism

structure TraceQuotientUniversalWitness
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis) where
  partition : ObservablePartition fg
  terminal : TerminalStableQuotient partition
  exact :
    forall s1 s2,
      partition.classOf s1 = partition.classOf s2 <->
        stateTraceEquivalent fg.graph s1 s2

def finiteTraceEquivalenceQuotientExists
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis) : Prop :=
  Nonempty (TraceQuotientUniversalWitness fg)

noncomputable def traceQuotientUniversalWitnessOfPartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    [DecidableEq p.Class]
    (hp : TraceQuotientPartition p) :
    TraceQuotientUniversalWitness fg where
  partition := p
  terminal := trace_quotient_partition_is_terminal hp
  exact := trace_quotient_partition_exact p hp

theorem partitionOfTraceQuotientUniversalWitness
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : TraceQuotientUniversalWitness fg) :
    TraceQuotientPartition w.partition := by
  constructor
  · exact w.terminal.stable
  · intro s1 s2 htrace
    exact (w.exact s1 s2).2 htrace

theorem finite_trace_equivalence_quotient_exists_iff_trace_quotient_partition_exists
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis} :
    finiteTraceEquivalenceQuotientExists fg <->
      Exists fun p : ObservablePartition fg => TraceQuotientPartition p := by
  constructor
  · intro h
    rcases h with ⟨w⟩
    exact ⟨w.partition, partitionOfTraceQuotientUniversalWitness w⟩
  · intro h
    rcases h with ⟨p, hp⟩
    let _ : DecidableEq p.Class := Classical.typeDecidableEq p.Class
    exact ⟨traceQuotientUniversalWitnessOfPartition hp⟩

theorem traceQuotientUniversalWitness_sameRelation
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w1 w2 : TraceQuotientUniversalWitness fg) :
    SamePartitionRelation w1.partition w2.partition := by
  intro s1 s2
  constructor
  · intro h
    exact (w2.exact s1 s2).2 ((w1.exact s1 s2).1 h)
  · intro h
    exact (w1.exact s1 s2).2 ((w2.exact s1 s2).1 h)

noncomputable def traceQuotientUniversalWitnesses_are_isomorphic
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w1 w2 : TraceQuotientUniversalWitness fg) :
    let _ : DecidableEq w1.partition.Class := Classical.typeDecidableEq w1.partition.Class
    let _ : DecidableEq w2.partition.Class := Classical.typeDecidableEq w2.partition.Class
    RealizedStableGraphIsomorphism
      w1.partition
      w2.partition
      w1.terminal.stable
      w2.terminal.stable := by
  let _ : DecidableEq w1.partition.Class := Classical.typeDecidableEq w1.partition.Class
  let _ : DecidableEq w2.partition.Class := Classical.typeDecidableEq w2.partition.Class
  exact same_relation_stable_partitions_are_isomorphic
    w1.terminal.stable
    w2.terminal.stable
    (traceQuotientUniversalWitness_sameRelation w1 w2)

noncomputable def traceQuotientUniversalWitnessFactor
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : TraceQuotientUniversalWitness fg)
    {q : ObservablePartition fg}
    (hq : StablePartition q) :
    let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
    let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
    ObfuscationMath.Theorems.ObservableQuotientFactor.RealizedStableGraphHomomorphism
      w.partition q w.terminal.stable hq := by
  let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
  let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
  simpa using terminalStableQuotientFactor (p := w.partition) (hp := w.terminal) (q := q) hq

end ObfuscationMath.Theorems.ObservableTraceQuotientWitness
