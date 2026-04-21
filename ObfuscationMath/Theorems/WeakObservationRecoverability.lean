import ObfuscationMath.Core.WeakObservation
import ObfuscationMath.Theorems.ObservationalRecoverability

namespace ObfuscationMath.Theorems.WeakObservationRecoverability

open ObfuscationMath.Core.WeakObservation
open ObfuscationMath.Core.ObservationalCongruence
open ObfuscationMath.Theorems.ObservationalRecoverability

abbrev WeakObservationalCongruence (m : WeakStepMachine) [DecidableEq m.ConcreteState] :=
  ObservationalCongruence (toObservationMachine (m := m))

def weakObservableGraphRecoverable {m : WeakStepMachine} [DecidableEq m.ConcreteState]
    (c : WeakObservationalCongruence m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible] : Prop :=
  observableGraphRecoverable c

theorem finite_tau_labeled_congruence_implies_observable_recoverable
    {m : WeakStepMachine}
    [DecidableEq m.ConcreteState]
    (c : WeakObservationalCongruence m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible] :
    weakObservableGraphRecoverable c := by
  exact finite_observational_congruence_implies_observable_recoverable c

end ObfuscationMath.Theorems.WeakObservationRecoverability
