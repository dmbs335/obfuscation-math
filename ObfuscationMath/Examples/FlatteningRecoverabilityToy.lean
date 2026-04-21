import ObfuscationMath.Applied.VM.WeakDispatcherQuotient
import ObfuscationMath.Theorems.FlatteningRecoverability

namespace ObfuscationMath.Examples.FlatteningRecoverabilityToy

open ObfuscationMath.Applied.VM.WeakDispatcherQuotient
open ObfuscationMath.Theorems.FlatteningRecoverability

example :
    flattenedCfgRecoverable weakDispatcherCongruence := by
  exact finite_dispatcher_faithful_quotient_implies_flattened_cfg_recoverable
    weakDispatcherCongruence

example :
    flattenedTraceRecoverable weakDispatcherCongruence := by
  exact finite_dispatcher_faithful_quotient_implies_flattened_trace_recoverable
    weakDispatcherCongruence

end ObfuscationMath.Examples.FlatteningRecoverabilityToy
