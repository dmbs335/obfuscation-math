import ObfuscationMath.Theorems.ObservableTraceQuotientWitness

namespace ObfuscationMath.Theorems.ObservableResidualTraceQuotient

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableTraceQuotient
open ObfuscationMath.Theorems.ObservableTraceQuotientWitness
open ObfuscationMath.Theorems.ObservableQuotientUniversal
open ObfuscationMath.Theorems.ObservableQuotientIsomorphism
open ObfuscationMath.Theorems.ObservableQuotientFactor

def residualTraceLanguage
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (g : ObservableGraph alpha vis)
    (src : alpha) : Trace vis -> Prop :=
  fun trace => graphAcceptsTrace g src trace

theorem stateTraceEquivalent_iff_residualTraceLanguage_eq
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (g : ObservableGraph alpha vis)
    (s1 s2 : alpha) :
    stateTraceEquivalent g s1 s2 <->
      residualTraceLanguage g s1 = residualTraceLanguage g s2 := by
  constructor
  · intro h
    funext trace
    apply propext
    exact h trace
  · intro h
    intro trace
    have hEq : residualTraceLanguage g s1 trace = residualTraceLanguage g s2 trace := by
      exact congrArg (fun f => f trace) h
    exact Iff.of_eq hEq

def ResidualTraceCharacterizingPartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) : Prop :=
  forall s1 s2,
    residualTraceLanguage fg.graph s1 = residualTraceLanguage fg.graph s2 ->
      p.classOf s1 = p.classOf s2

def ResidualTraceQuotientPartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) : Prop :=
  StablePartition p /\ ResidualTraceCharacterizingPartition p

theorem residualTraceCharacterizingPartition_iff_traceCharacterizingPartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) :
    ResidualTraceCharacterizingPartition p <->
      TraceCharacterizingPartition p := by
  constructor
  · intro h s1 s2 htrace
    exact h s1 s2 ((stateTraceEquivalent_iff_residualTraceLanguage_eq fg.graph s1 s2).1 htrace)
  · intro h s1 s2 hlang
    exact h s1 s2 ((stateTraceEquivalent_iff_residualTraceLanguage_eq fg.graph s1 s2).2 hlang)

theorem residualTraceQuotientPartition_iff_traceQuotientPartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) :
    ResidualTraceQuotientPartition p <->
      TraceQuotientPartition p := by
  constructor
  · intro h
    exact ⟨h.1, (residualTraceCharacterizingPartition_iff_traceCharacterizingPartition p).1 h.2⟩
  · intro h
    exact ⟨h.1, (residualTraceCharacterizingPartition_iff_traceCharacterizingPartition p).2 h.2⟩

structure ResidualTraceQuotientUniversalWitness
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis) where
  partition : ObservablePartition fg
  terminal : TerminalStableQuotient partition
  exact :
    forall s1 s2,
      partition.classOf s1 = partition.classOf s2 <->
        residualTraceLanguage fg.graph s1 = residualTraceLanguage fg.graph s2

def finiteResidualTraceQuotientExists
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis) : Prop :=
  Nonempty (ResidualTraceQuotientUniversalWitness fg)

noncomputable def residualTraceQuotientUniversalWitnessOfPartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    [DecidableEq p.Class]
    (hp : ResidualTraceQuotientPartition p) :
    ResidualTraceQuotientUniversalWitness fg where
  partition := p
  terminal := trace_quotient_partition_is_terminal
    ((residualTraceQuotientPartition_iff_traceQuotientPartition p).1 hp)
  exact := by
    intro s1 s2
    constructor
    · intro h
      exact (stateTraceEquivalent_iff_residualTraceLanguage_eq fg.graph s1 s2).1
        ((stable_partition_sameClass_implies_traceEquivalent p hp.1) h)
    · intro hlang
      exact hp.2 s1 s2 hlang

noncomputable def traceQuotientUniversalWitnessOfResidualWitness
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : ResidualTraceQuotientUniversalWitness fg) :
    TraceQuotientUniversalWitness fg where
  partition := w.partition
  terminal := w.terminal
  exact := by
    intro s1 s2
    constructor
    · intro h
      exact (stateTraceEquivalent_iff_residualTraceLanguage_eq fg.graph s1 s2).2
        ((w.exact s1 s2).1 h)
    · intro htrace
      exact (w.exact s1 s2).2
        ((stateTraceEquivalent_iff_residualTraceLanguage_eq fg.graph s1 s2).1 htrace)

noncomputable def residualTraceQuotientUniversalWitnessOfTraceWitness
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : TraceQuotientUniversalWitness fg) :
    ResidualTraceQuotientUniversalWitness fg where
  partition := w.partition
  terminal := w.terminal
  exact := by
    intro s1 s2
    constructor
    · intro h
      exact (stateTraceEquivalent_iff_residualTraceLanguage_eq fg.graph s1 s2).1
        ((w.exact s1 s2).1 h)
    · intro hlang
      exact (w.exact s1 s2).2
        ((stateTraceEquivalent_iff_residualTraceLanguage_eq fg.graph s1 s2).2 hlang)

theorem partitionOfResidualTraceQuotientUniversalWitness
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : ResidualTraceQuotientUniversalWitness fg) :
    ResidualTraceQuotientPartition w.partition := by
  constructor
  · exact w.terminal.stable
  · intro s1 s2 hlang
    exact (w.exact s1 s2).2 hlang

theorem finite_residual_trace_quotient_exists_iff_residual_trace_quotient_partition_exists
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis} :
    finiteResidualTraceQuotientExists fg <->
      Exists fun p : ObservablePartition fg => ResidualTraceQuotientPartition p := by
  constructor
  · intro h
    rcases h with ⟨w⟩
    exact ⟨w.partition, partitionOfResidualTraceQuotientUniversalWitness w⟩
  · intro h
    rcases h with ⟨p, hp⟩
    let _ : DecidableEq p.Class := Classical.typeDecidableEq p.Class
    exact ⟨residualTraceQuotientUniversalWitnessOfPartition hp⟩

theorem finite_residual_trace_quotient_exists_iff_finite_trace_equivalence_quotient_exists
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis} :
    finiteResidualTraceQuotientExists fg <->
      finiteTraceEquivalenceQuotientExists fg := by
  constructor
  · intro h
    rcases h with ⟨w⟩
    exact ⟨traceQuotientUniversalWitnessOfResidualWitness w⟩
  · intro h
    rcases h with ⟨w⟩
    exact ⟨residualTraceQuotientUniversalWitnessOfTraceWitness w⟩

theorem residualTraceQuotientUniversalWitness_sameRelation
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w1 w2 : ResidualTraceQuotientUniversalWitness fg) :
    SamePartitionRelation w1.partition w2.partition := by
  exact traceQuotientUniversalWitness_sameRelation
    (traceQuotientUniversalWitnessOfResidualWitness w1)
    (traceQuotientUniversalWitnessOfResidualWitness w2)

noncomputable def residualTraceQuotientUniversalWitnesses_are_isomorphic
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w1 w2 : ResidualTraceQuotientUniversalWitness fg) :
    let _ : DecidableEq w1.partition.Class := Classical.typeDecidableEq w1.partition.Class
    let _ : DecidableEq w2.partition.Class := Classical.typeDecidableEq w2.partition.Class
    RealizedStableGraphIsomorphism
      w1.partition
      w2.partition
      w1.terminal.stable
      w2.terminal.stable := by
  exact traceQuotientUniversalWitnesses_are_isomorphic
    (traceQuotientUniversalWitnessOfResidualWitness w1)
    (traceQuotientUniversalWitnessOfResidualWitness w2)

noncomputable def residualTraceQuotientUniversalWitnessFactor
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : ResidualTraceQuotientUniversalWitness fg)
    {q : ObservablePartition fg}
    (hq : StablePartition q) :
    let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
    let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
    RealizedStableGraphHomomorphism w.partition q w.terminal.stable hq := by
  exact terminalStableQuotientFactor w.terminal hq

end ObfuscationMath.Theorems.ObservableResidualTraceQuotient
