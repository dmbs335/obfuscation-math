import ObfuscationMath.Applied.VM.WeakDispatcherQuotient

namespace ObfuscationMath.Examples.WeakDispatcherVMToy

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.WeakObservation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservationalCongruence
open ObfuscationMath.Theorems.WeakObservationRecoverability
open ObfuscationMath.Theorems.WeakObservableTraceRecoverability
open ObfuscationMath.Theorems.ObservableTraceRecoverability
open ObfuscationMath.Applied.VM.WeakDispatcherQuotient

example :
    weakDispatcherCongruence.classOf WeakVMState.entryZeroClean =
      weakDispatcherCongruence.classOf WeakVMState.pushZeroHandler := by
  rfl

example :
    weakDispatcherCongruence.classOf WeakVMState.entryNonzeroDirty =
      weakDispatcherCongruence.classOf WeakVMState.pushNonzeroHandler := by
  rfl

example :
    weakObservableGraphRecoverable weakDispatcherCongruence := by
  exact finite_tau_labeled_congruence_implies_observable_recoverable weakDispatcherCongruence

example :
    weakObservableTraceRecoverable weakDispatcherCongruence := by
  exact finite_tau_labeled_congruence_implies_trace_recoverable weakDispatcherCongruence

example :
    observableGraphHasEdge (recoveredObservableGraph weakDispatcherCongruence)
      WeakVMClass.pushZero WeakVMVisible.pushLit WeakVMClass.zeroResult := by
  have hsemantic :
      semanticObservableEdge weakDispatcherCongruence
        WeakVMClass.pushZero WeakVMVisible.pushLit WeakVMClass.zeroResult := by
    refine ⟨WeakVMState.entryZeroClean, rfl, ?_⟩
    rw [weakDispatcherProjectedObserve_eq WeakVMState.entryZeroClean]
    exact List.mem_cons_self _ _
  exact
    (finite_tau_labeled_congruence_implies_observable_recoverable weakDispatcherCongruence
      WeakVMClass.pushZero WeakVMVisible.pushLit WeakVMClass.zeroResult).2 hsemantic

example :
    graphAcceptsTrace (recoveredObservableGraph weakDispatcherCongruence)
      WeakVMClass.pushZero [WeakVMVisible.pushLit, WeakVMVisible.jumpZero] := by
  have htrace :
      semanticTrace weakDispatcherCongruence
        WeakVMClass.pushZero [WeakVMVisible.pushLit, WeakVMVisible.jumpZero] WeakVMClass.halt := by
    refine ⟨WeakVMClass.zeroResult, ?_, ?_⟩
    · refine ⟨WeakVMState.entryZeroClean, rfl, ?_⟩
      rw [weakDispatcherProjectedObserve_eq WeakVMState.entryZeroClean]
      exact List.mem_cons_self _ _
    · refine ⟨WeakVMClass.halt, ?_, rfl⟩
      refine ⟨WeakVMState.jumpZeroHandler, rfl, ?_⟩
      rw [weakDispatcherProjectedObserve_eq WeakVMState.jumpZeroHandler]
      exact List.mem_cons_self _ _
  have hsemantic :
      semanticAcceptsTrace weakDispatcherCongruence
        WeakVMClass.pushZero [WeakVMVisible.pushLit, WeakVMVisible.jumpZero] := by
    exact ⟨WeakVMClass.halt, htrace⟩
  exact
    (recovered_trace_language_exact weakDispatcherCongruence
      WeakVMClass.pushZero [WeakVMVisible.pushLit, WeakVMVisible.jumpZero]).2 hsemantic

example :
    graphAcceptsTrace (recoveredObservableGraph weakDispatcherCongruence)
      WeakVMClass.pushNonzero [WeakVMVisible.pushLit, WeakVMVisible.add] := by
  have htrace :
      semanticTrace weakDispatcherCongruence
        WeakVMClass.pushNonzero [WeakVMVisible.pushLit, WeakVMVisible.add] WeakVMClass.halt := by
    refine ⟨WeakVMClass.nonzeroResult, ?_, ?_⟩
    · refine ⟨WeakVMState.entryNonzeroClean, rfl, ?_⟩
      rw [weakDispatcherProjectedObserve_eq WeakVMState.entryNonzeroClean]
      exact List.mem_cons_self _ _
    · refine ⟨WeakVMClass.halt, ?_, rfl⟩
      refine ⟨WeakVMState.addHandler, rfl, ?_⟩
      rw [weakDispatcherProjectedObserve_eq WeakVMState.addHandler]
      exact List.mem_cons_self _ _
  have hsemantic :
      semanticAcceptsTrace weakDispatcherCongruence
        WeakVMClass.pushNonzero [WeakVMVisible.pushLit, WeakVMVisible.add] := by
    exact ⟨WeakVMClass.halt, htrace⟩
  exact
    (recovered_trace_language_exact weakDispatcherCongruence
      WeakVMClass.pushNonzero [WeakVMVisible.pushLit, WeakVMVisible.add]).2 hsemantic

end ObfuscationMath.Examples.WeakDispatcherVMToy
