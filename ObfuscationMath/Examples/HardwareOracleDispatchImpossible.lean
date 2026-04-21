import ObfuscationMath.Theorems.OracleImpossibility

namespace ObfuscationMath.Examples.HardwareOracleDispatchImpossible

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.OracleObservation
open ObfuscationMath.Theorems.ImpossibilityCharacterization
open ObfuscationMath.Theorems.OracleImpossibility
open ObfuscationMath.Theorems.ObservationalQuotientExistence

inductive LocalState where
  | sampleHardware
  | halted
deriving DecidableEq, Repr

inductive Anchor where
  | probe
  | dispatched
deriving DecidableEq, Repr

def machine : OracleObservationMachine where
  LocalState := LocalState
  Oracle := Nat
  Visible := Nat
  Anchor := Anchor
  initialLocal := LocalState.sampleHardware
  initialOracle := 0
  observe
    | LocalState.sampleHardware, reading =>
        [(reading, (LocalState.halted, reading))]
    | LocalState.halted, _ => []
  anchor
    | LocalState.sampleHardware => Anchor.probe
    | LocalState.halted => Anchor.dispatched
  anchors := [Anchor.probe, Anchor.dispatched]
  anchor_mem := by
    intro s
    cases s with
    | sampleHardware =>
        exact List.mem_cons_self _ _
    | halted =>
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

theorem sampleHardware_projectedObserve
    (reading : Nat) :
    anchorProjectedObserve
        (m := toObservationMachine machine)
        (oracleState LocalState.sampleHardware reading) =
      [(reading, Anchor.dispatched)] := by
  rfl

theorem sampleHardware_readings_not_equivalent
    {r1 r2 : Nat}
    (hne : r1 ≠ r2) :
    Not (oracleObservationSupportEquivalent machine LocalState.sampleHardware r1 r2) := by
  intro hequiv
  have hequiv' :
      observationSupportEquivalent
        (m := toObservationMachine machine)
        (oracleState LocalState.sampleHardware r1)
        (oracleState LocalState.sampleHardware r2) := by
    simpa [oracleObservationSupportEquivalent] using hequiv
  have hmem :
      List.Mem (r1, Anchor.dispatched)
        (anchorProjectedObserve
          (m := toObservationMachine machine)
          (oracleState LocalState.sampleHardware r1)) := by
    rw [sampleHardware_projectedObserve]
    exact List.mem_cons_self _ _
  have hmem' := (hequiv'.2 (r1, Anchor.dispatched)).1 hmem
  rw [sampleHardware_projectedObserve] at hmem'
  rcases List.mem_cons.1 hmem' with hpair | hnil
  · exact hne ((Prod.mk.inj hpair).1)
  · cases hnil

theorem sampleHardware_range_pairwise
    (n : Nat) :
      List.Pairwise
      (fun r1 r2 =>
        Not (oracleObservationSupportEquivalent
          machine LocalState.sampleHardware r1 r2))
      (List.range n) := by
  have hrange : List.Pairwise (fun a b : Nat => a ≠ b) (List.range n) := by
    simpa [List.Nodup] using List.nodup_range n
  simpa using
    hrange.map (fun reading => reading) (fun r1 r2 hne =>
      sampleHardware_readings_not_equivalent hne)

theorem hardware_dispatch_has_unbounded_oracle_support_family :
    hasUnboundedOracleSupportFamily machine := by
  refine ⟨LocalState.sampleHardware, ?_⟩
  intro bound
  refine ⟨List.range (bound + 1), ?_, sampleHardware_range_pairwise (bound + 1)⟩
  rw [List.length_range]
  exact Nat.lt_succ_self bound

example : Not (finiteObservationalQuotientExists (toObservationMachine machine)) := by
  exact
    no_finite_observational_quotient_of_unbounded_oracle_support_family
      hardware_dispatch_has_unbounded_oracle_support_family

example : Not (exactObservableRecoverable (toObservationMachine machine)) := by
  exact
    not_exact_observable_recoverable_of_unbounded_oracle_support_family
      hardware_dispatch_has_unbounded_oracle_support_family

end ObfuscationMath.Examples.HardwareOracleDispatchImpossible
