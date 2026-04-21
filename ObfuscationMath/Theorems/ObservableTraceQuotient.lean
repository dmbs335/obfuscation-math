import ObfuscationMath.Theorems.ObservableMinimizationCorrectness
import ObfuscationMath.Theorems.ObservableMinimizationCoarsest

namespace ObfuscationMath.Theorems.ObservableTraceQuotient

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableBisimulationTrace
open ObfuscationMath.Theorems.ObservableMinimizationCorrectness
open ObfuscationMath.Theorems.ObservableMinimizationCoarsest

def stateTraceEquivalent
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (g : ObservableGraph alpha vis)
    (s1 s2 : alpha) : Prop :=
  traceEquivalentUnder g g s1 s2

def TraceCharacterizingPartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) : Prop :=
  forall s1 s2,
    stateTraceEquivalent fg.graph s1 s2 ->
      p.classOf s1 = p.classOf s2

def TraceQuotientPartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) : Prop :=
  StablePartition p /\ TraceCharacterizingPartition p

theorem stable_partition_sameClass_implies_traceEquivalent
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (hstable : StablePartition p)
    [DecidableEq p.Class]
    {s1 s2 : alpha} :
    p.classOf s1 = p.classOf s2 ->
      stateTraceEquivalent fg.graph s1 s2 := by
  intro hclass trace
  constructor
  · intro htrace
    have hquot1 :
        graphAcceptsTrace (stablePartitionGraph p hstable) (p.classOf s1) trace := by
      exact (stable_partition_preserves_trace_membership p hstable s1 trace).1 htrace
    have hquot2 :
        graphAcceptsTrace (stablePartitionGraph p hstable) (p.classOf s2) trace := by
      simpa [hclass] using hquot1
    exact (stable_partition_preserves_trace_membership p hstable s2 trace).2 hquot2
  · intro htrace
    have hquot2 :
        graphAcceptsTrace (stablePartitionGraph p hstable) (p.classOf s2) trace := by
      exact (stable_partition_preserves_trace_membership p hstable s2 trace).1 htrace
    have hquot1 :
        graphAcceptsTrace (stablePartitionGraph p hstable) (p.classOf s1) trace := by
      simpa [hclass] using hquot2
    exact (stable_partition_preserves_trace_membership p hstable s1 trace).2 hquot1

theorem trace_characterizing_partition_refines_stable
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (htrace : TraceCharacterizingPartition p)
    {q : ObservablePartition fg}
    (hqstable : StablePartition q) :
    PartitionRefines p q := by
  let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
  intro s1 s2 hqclass
  exact htrace s1 s2 (stable_partition_sameClass_implies_traceEquivalent q hqstable hqclass)

theorem trace_quotient_partition_exact
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class]
    (hp : TraceQuotientPartition p)
    (s1 s2 : alpha) :
    p.classOf s1 = p.classOf s2 <->
      stateTraceEquivalent fg.graph s1 s2 := by
  constructor
  · exact stable_partition_sameClass_implies_traceEquivalent p hp.1
  · intro htrace
    exact hp.2 s1 s2 htrace

theorem trace_quotient_partition_is_coarsest
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class]
    (hp : TraceQuotientPartition p) :
    CoarsestStablePartition p := by
  constructor
  · exact hp.1
  · intro q hqstable
    exact trace_characterizing_partition_refines_stable p hp.2 hqstable

theorem trace_quotient_partition_unique
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    [DecidableEq p.Class]
    [DecidableEq q.Class]
    (hp : TraceQuotientPartition p)
    (hq : TraceQuotientPartition q) :
    SamePartitionRelation p q := by
  exact coarsest_stable_partition_unique
    (trace_quotient_partition_is_coarsest p hp)
    (trace_quotient_partition_is_coarsest q hq)

end ObfuscationMath.Theorems.ObservableTraceQuotient
