import ObfuscationMath.Theorems.ImpossibilityCharacterization

namespace ObfuscationMath.Examples.DataDependentDispatchImpossible

open ObfuscationMath.Core.Observation
open ObfuscationMath.Theorems.ImpossibilityCharacterization
open ObfuscationMath.Theorems.ObservationalQuotientExistence

inductive State where
  | dispatch (payload : Nat)
  | halt
deriving DecidableEq, Repr

inductive Anchor where
  | dispatcher
  | halted
deriving DecidableEq, Repr

def machine : ObservationMachine where
  ConcreteState := State
  Visible := Nat
  Anchor := Anchor
  initial := State.dispatch 0
  observe
    | State.dispatch payload => [(payload, State.halt)]
    | State.halt => []
  anchor
    | State.dispatch _ => Anchor.dispatcher
    | State.halt => Anchor.halted
  anchors := [Anchor.dispatcher, Anchor.halted]
  anchor_mem := by
    intro s
    cases s with
    | dispatch =>
        exact List.mem_cons_self _ _
    | halt =>
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

def dispatchPrefix (n : Nat) : List State :=
  (List.range n).map State.dispatch

theorem dispatch_states_not_observationSupportEquivalent
    {n m : Nat}
    (hne : n ≠ m) :
    ¬ observationSupportEquivalent (m := machine) (State.dispatch n) (State.dispatch m) := by
  intro hequiv
  have hmem :
      List.Mem (n, Anchor.halted)
        (anchorProjectedObserve (m := machine) (State.dispatch n)) := by
    exact List.mem_cons_self _ _
  have hmem' := (hequiv.2 (n, Anchor.halted)).1 hmem
  have hEq : n = m := by
    have hPairMem : List.Mem (n, Anchor.halted) [(m, Anchor.halted)] := by
      simpa [anchorProjectedObserve, machine] using hmem'
    have hPair : (n, Anchor.halted) = (m, Anchor.halted) := by
      rcases List.mem_cons.1 hPairMem with hEq | hNil
      · exact hEq
      · cases hNil
    exact (Prod.mk.inj hPair).1
  exact hne hEq

theorem dispatchPrefix_pairwise
    (n : Nat) :
    List.Pairwise
      (fun s1 s2 => ¬ observationSupportEquivalent (m := machine) s1 s2)
      (dispatchPrefix n) := by
  have hrange : List.Pairwise (fun a b : Nat => a ≠ b) (List.range n) := by
    simpa [List.Nodup] using List.nodup_range n
  simpa [dispatchPrefix] using
    hrange.map State.dispatch (fun a b hab =>
      dispatch_states_not_observationSupportEquivalent hab)

theorem data_dependent_dispatch_has_unbounded_observation_support_family :
    hasUnboundedObservationSupportFamily machine := by
  intro bound
  refine ⟨dispatchPrefix (bound + 1), ?_, dispatchPrefix_pairwise (bound + 1)⟩
  simp [dispatchPrefix]

example : ¬ finiteObservationalQuotientExists machine := by
  exact
    no_finite_observational_quotient_of_unbounded_observation_support_family
      data_dependent_dispatch_has_unbounded_observation_support_family

example : ¬ exactObservableRecoverable machine := by
  exact
    not_exact_observable_recoverable_of_unbounded_observation_support_family
      data_dependent_dispatch_has_unbounded_observation_support_family

end ObfuscationMath.Examples.DataDependentDispatchImpossible
