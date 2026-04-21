import ObfuscationMath.Core.ObservableTrace
import ObfuscationMath.Theorems.ObservationalRecoverability

namespace ObfuscationMath.Theorems.ObservableTraceRecoverability

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservationalCongruence
open ObfuscationMath.Theorems.ObservationalRecoverability

def observableTraceRecoverable {m : ObservationMachine} (c : ObservationalCongruence m)
    [DecidableEq c.Class] [DecidableEq m.Visible] : Prop :=
  forall src trace dst,
    graphTrace (recoveredObservableGraph c) src trace dst <->
      semanticTrace c src trace dst

theorem recovered_observable_trace_exact
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible] :
    observableTraceRecoverable c := by
  intro src trace
  induction trace generalizing src with
  | nil =>
      intro dst
      simp [graphTrace, semanticTrace]
  | cons act rest ih =>
      intro dst
      simp [graphTrace, semanticTrace, ih, recovered_observable_graph_exact c]

theorem finite_observational_congruence_implies_trace_recoverable
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible] :
    observableTraceRecoverable c := by
  exact recovered_observable_trace_exact c

theorem recovered_trace_language_exact
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible]
    (src : c.Class)
    (trace : Trace m.Visible) :
    graphAcceptsTrace (recoveredObservableGraph c) src trace <->
      semanticAcceptsTrace c src trace := by
  constructor
  · intro h
    rcases h with ⟨dst, htrace⟩
    exact ⟨dst, (recovered_observable_trace_exact c src trace dst).1 htrace⟩
  · intro h
    rcases h with ⟨dst, htrace⟩
    exact ⟨dst, (recovered_observable_trace_exact c src trace dst).2 htrace⟩

end ObfuscationMath.Theorems.ObservableTraceRecoverability
