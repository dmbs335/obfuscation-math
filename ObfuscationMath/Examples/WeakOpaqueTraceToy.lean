import ObfuscationMath.Theorems.ObservableTraceRecoverability
import ObfuscationMath.Theorems.WeakObservableTraceRecoverability
import ObfuscationMath.Examples.WeakOpaquePredicateToy

namespace ObfuscationMath.Examples.WeakOpaqueTraceToy

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservationalCongruence
open ObfuscationMath.Theorems.ObservableTraceRecoverability
open ObfuscationMath.Theorems.WeakObservableTraceRecoverability
open ObfuscationMath.Examples.WeakOpaquePredicateToy

example :
    weakObservableTraceRecoverable weakToyCongruence := by
  exact finite_tau_labeled_congruence_implies_trace_recoverable weakToyCongruence

example :
    graphAcceptsTrace (recoveredObservableGraph weakToyCongruence)
      WeakToyClass.body [WeakToyVisible.emit] := by
  have htrace :
      semanticTrace weakToyCongruence
        WeakToyClass.body [WeakToyVisible.emit] WeakToyClass.done := by
    show Exists fun mid =>
      semanticObservableEdge weakToyCongruence
        WeakToyClass.body WeakToyVisible.emit mid /\
        semanticTrace weakToyCongruence mid [] WeakToyClass.done
    refine Exists.intro WeakToyClass.done ?_
    constructor
    · show semanticObservableEdge weakToyCongruence
          WeakToyClass.body WeakToyVisible.emit WeakToyClass.done
      refine Exists.intro WeakToyState.entry ?_
      constructor
      · rfl
      · rw [weakToyProjectedObserve_eq WeakToyState.entry]
        exact List.mem_cons_self _ _
    · rfl
  have hsemantic :
      semanticAcceptsTrace weakToyCongruence
        WeakToyClass.body [WeakToyVisible.emit] := by
    exact Exists.intro WeakToyClass.done htrace
  exact
    (recovered_trace_language_exact weakToyCongruence
      WeakToyClass.body [WeakToyVisible.emit]).2 hsemantic

end ObfuscationMath.Examples.WeakOpaqueTraceToy
