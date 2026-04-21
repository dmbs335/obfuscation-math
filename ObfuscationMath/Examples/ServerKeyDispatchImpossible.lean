import ObfuscationMath.Theorems.OracleImpossibility

namespace ObfuscationMath.Examples.ServerKeyDispatchImpossible

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.OracleObservation
open ObfuscationMath.Theorems.ImpossibilityCharacterization
open ObfuscationMath.Theorems.OracleImpossibility
open ObfuscationMath.Theorems.ObservationalQuotientExistence

inductive LocalState where
  | waitingForKey
  | halted
deriving DecidableEq, Repr

inductive Anchor where
  | stub
  | payload
deriving DecidableEq, Repr

def machine : OracleObservationMachine where
  LocalState := LocalState
  Oracle := Nat
  Visible := Nat
  Anchor := Anchor
  initialLocal := LocalState.waitingForKey
  initialOracle := 0
  observe
    | LocalState.waitingForKey, key => [(key, (LocalState.halted, key))]
    | LocalState.halted, _ => []
  anchor
    | LocalState.waitingForKey => Anchor.stub
    | LocalState.halted => Anchor.payload
  anchors := [Anchor.stub, Anchor.payload]
  anchor_mem := by
    intro s
    cases s with
    | waitingForKey =>
        exact List.mem_cons_self _ _
    | halted =>
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

theorem waitingForKey_projectedObserve
    (key : Nat) :
    anchorProjectedObserve
        (m := toObservationMachine machine)
        (oracleState LocalState.waitingForKey key) =
      [(key, Anchor.payload)] := by
  rfl

theorem waitingForKey_keys_not_equivalent
    {k1 k2 : Nat}
    (hne : k1 ≠ k2) :
    Not (oracleObservationSupportEquivalent machine LocalState.waitingForKey k1 k2) := by
  intro hequiv
  have hequiv' :
      observationSupportEquivalent
        (m := toObservationMachine machine)
        (oracleState LocalState.waitingForKey k1)
        (oracleState LocalState.waitingForKey k2) := by
    simpa [oracleObservationSupportEquivalent] using hequiv
  have hmem :
      List.Mem (k1, Anchor.payload)
        (anchorProjectedObserve
          (m := toObservationMachine machine)
          (oracleState LocalState.waitingForKey k1)) := by
    rw [waitingForKey_projectedObserve]
    exact List.mem_cons_self _ _
  have hmem' := (hequiv'.2 (k1, Anchor.payload)).1 hmem
  rw [waitingForKey_projectedObserve] at hmem'
  rcases List.mem_cons.1 hmem' with hpair | hnil
  · exact hne ((Prod.mk.inj hpair).1)
  · cases hnil

theorem waitingForKey_range_pairwise
    (n : Nat) :
      List.Pairwise
      (fun k1 k2 =>
        Not (oracleObservationSupportEquivalent
          machine LocalState.waitingForKey k1 k2))
      (List.range n) := by
  have hrange : List.Pairwise (fun a b : Nat => a ≠ b) (List.range n) := by
    simpa [List.Nodup] using List.nodup_range n
  simpa using
    hrange.map (fun key => key) (fun k1 k2 hne =>
      waitingForKey_keys_not_equivalent hne)

theorem server_key_dispatch_has_unbounded_oracle_support_family :
    hasUnboundedOracleSupportFamily machine := by
  refine ⟨LocalState.waitingForKey, ?_⟩
  intro bound
  refine ⟨List.range (bound + 1), ?_, waitingForKey_range_pairwise (bound + 1)⟩
  rw [List.length_range]
  exact Nat.lt_succ_self bound

example : Not (finiteObservationalQuotientExists (toObservationMachine machine)) := by
  exact
    no_finite_observational_quotient_of_unbounded_oracle_support_family
      server_key_dispatch_has_unbounded_oracle_support_family

example : Not (exactObservableRecoverable (toObservationMachine machine)) := by
  exact
    not_exact_observable_recoverable_of_unbounded_oracle_support_family
      server_key_dispatch_has_unbounded_oracle_support_family

end ObfuscationMath.Examples.ServerKeyDispatchImpossible
