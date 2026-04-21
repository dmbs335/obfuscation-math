import ObfuscationMath.Theorems.ObservableQuotientFactor
import ObfuscationMath.Theorems.ObservableTraceQuotient

namespace ObfuscationMath.Theorems.ObservableQuotientUniversal

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableMinimizationCoarsest
open ObfuscationMath.Theorems.ObservableQuotientFactor
open ObfuscationMath.Theorems.ObservableTraceQuotient

structure TerminalStableQuotient
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) where
  stable : StablePartition p
  factor :
    forall {q : ObservablePartition fg} (hq : StablePartition q),
      let _ : DecidableEq p.Class := Classical.typeDecidableEq p.Class
      let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
      Nonempty (RealizedStableGraphHomomorphism p q stable hq)

noncomputable def terminalStableQuotientFactor
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (hp : TerminalStableQuotient p)
    {q : ObservablePartition fg}
    (hq : StablePartition q) :
    let _ : DecidableEq p.Class := Classical.typeDecidableEq p.Class
    let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
    RealizedStableGraphHomomorphism p q hp.stable hq := by
  let _ : DecidableEq p.Class := Classical.typeDecidableEq p.Class
  let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
  simpa using Classical.choice (hp.factor hq)

noncomputable def coarsest_stable_partition_is_terminal
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (hp : CoarsestStablePartition p) :
    TerminalStableQuotient p where
  stable := hp.1
  factor := by
    intro q hq
    let _ : DecidableEq p.Class := Classical.typeDecidableEq p.Class
    let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
    exact Nonempty.intro (stable_partition_factors_through_coarsest hp hq)

noncomputable def trace_quotient_partition_is_terminal
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    [DecidableEq p.Class]
    (hp : TraceQuotientPartition p) :
    TerminalStableQuotient p :=
  coarsest_stable_partition_is_terminal
    (trace_quotient_partition_is_coarsest p hp)

noncomputable def minimizationCandidate_is_terminal_if_stable
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis)
    (hstable : StablePartition (minimizationCandidate fg)) :
    TerminalStableQuotient (minimizationCandidate fg) :=
  coarsest_stable_partition_is_terminal
    (minimizationCandidate_coarsest_if_stable fg hstable)

end ObfuscationMath.Theorems.ObservableQuotientUniversal
