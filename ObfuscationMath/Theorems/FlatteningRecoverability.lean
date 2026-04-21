import ObfuscationMath.Theorems.WeakObservationRecoverability
import ObfuscationMath.Theorems.WeakObservableTraceRecoverability

namespace ObfuscationMath.Theorems.FlatteningRecoverability

open ObfuscationMath.Core.WeakObservation
open ObfuscationMath.Theorems.WeakObservationRecoverability
open ObfuscationMath.Theorems.WeakObservableTraceRecoverability

abbrev FlattenedProgram := WeakStepMachine

abbrev DispatcherFaithfulQuotient (m : FlattenedProgram) [DecidableEq m.ConcreteState] :=
  WeakObservationalCongruence m

def flattenedCfgRecoverable {m : FlattenedProgram} [DecidableEq m.ConcreteState]
    (c : DispatcherFaithfulQuotient m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible] : Prop :=
  weakObservableGraphRecoverable c

def flattenedTraceRecoverable {m : FlattenedProgram} [DecidableEq m.ConcreteState]
    (c : DispatcherFaithfulQuotient m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible] : Prop :=
  weakObservableTraceRecoverable c

theorem finite_dispatcher_faithful_quotient_implies_flattened_cfg_recoverable
    {m : FlattenedProgram}
    [DecidableEq m.ConcreteState]
    (c : DispatcherFaithfulQuotient m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible] :
    flattenedCfgRecoverable c := by
  exact finite_tau_labeled_congruence_implies_observable_recoverable c

theorem finite_dispatcher_faithful_quotient_implies_flattened_trace_recoverable
    {m : FlattenedProgram}
    [DecidableEq m.ConcreteState]
    (c : DispatcherFaithfulQuotient m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible] :
    flattenedTraceRecoverable c := by
  exact finite_tau_labeled_congruence_implies_trace_recoverable c

end ObfuscationMath.Theorems.FlatteningRecoverability
