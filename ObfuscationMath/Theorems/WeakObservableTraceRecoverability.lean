import ObfuscationMath.Theorems.ObservableTraceRecoverability
import ObfuscationMath.Theorems.WeakObservationRecoverability

namespace ObfuscationMath.Theorems.WeakObservableTraceRecoverability

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.WeakObservation
open ObfuscationMath.Theorems.ObservableTraceRecoverability
open ObfuscationMath.Theorems.WeakObservationRecoverability

def weakObservableTraceRecoverable {m : WeakStepMachine} [DecidableEq m.ConcreteState]
    (c : WeakObservationalCongruence m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible] : Prop :=
  observableTraceRecoverable c

theorem finite_tau_labeled_congruence_implies_trace_recoverable
    {m : WeakStepMachine}
    [DecidableEq m.ConcreteState]
    (c : WeakObservationalCongruence m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible] :
    weakObservableTraceRecoverable c := by
  exact finite_observational_congruence_implies_trace_recoverable c

end ObfuscationMath.Theorems.WeakObservableTraceRecoverability
