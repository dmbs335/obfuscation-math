import ObfuscationMath.Core.OracleObservation
import ObfuscationMath.Theorems.ImpossibilityCharacterization

namespace ObfuscationMath.Theorems.OracleImpossibility

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.OracleObservation
open ObfuscationMath.Theorems.ImpossibilityCharacterization
open ObfuscationMath.Theorems.ObservationalQuotientExistence

def oracleObservationSupportEquivalent
    (m : OracleObservationMachine)
    (loc : m.LocalState)
    (o1 o2 : m.Oracle) : Prop :=
  observationSupportEquivalent
    (m := toObservationMachine m)
    (oracleState loc o1)
    (oracleState loc o2)

def hasUnboundedOracleSupportFamilyAt
    (m : OracleObservationMachine)
    (loc : m.LocalState) : Prop :=
  forall bound : Nat,
    Exists fun os : List m.Oracle =>
      bound < os.length /\
      List.Pairwise
        (fun o1 o2 => Not (oracleObservationSupportEquivalent m loc o1 o2))
        os

def hasUnboundedOracleSupportFamily
    (m : OracleObservationMachine) : Prop :=
  Exists fun loc => hasUnboundedOracleSupportFamilyAt m loc

theorem oracle_support_family_at_implies_unbounded_observation_support_family
    {m : OracleObservationMachine}
    {loc : m.LocalState}
    (hfamily : hasUnboundedOracleSupportFamilyAt m loc) :
    hasUnboundedObservationSupportFamily (toObservationMachine m) := by
  intro bound
  rcases hfamily bound with ⟨oracles, hlarge, hpair⟩
  refine ⟨oracles.map (fun oracle => oracleState loc oracle), ?_, ?_⟩
  · simpa using hlarge
  · simpa [oracleObservationSupportEquivalent] using
      hpair.map
        (fun oracle => oracleState loc oracle)
        (fun o1 o2 hnot => hnot)

theorem oracle_support_family_implies_unbounded_observation_support_family
    {m : OracleObservationMachine}
    (hfamily : hasUnboundedOracleSupportFamily m) :
    hasUnboundedObservationSupportFamily (toObservationMachine m) := by
  rcases hfamily with ⟨loc, hlocal⟩
  exact
    oracle_support_family_at_implies_unbounded_observation_support_family hlocal

theorem no_finite_observational_quotient_of_unbounded_oracle_support_family
    {m : OracleObservationMachine}
    (hfamily : hasUnboundedOracleSupportFamily m) :
    Not (finiteObservationalQuotientExists (toObservationMachine m)) := by
  exact
    no_finite_observational_quotient_of_unbounded_observation_support_family
      (oracle_support_family_implies_unbounded_observation_support_family hfamily)

theorem not_exact_observable_recoverable_of_unbounded_oracle_support_family
    {m : OracleObservationMachine}
    (hfamily : hasUnboundedOracleSupportFamily m) :
    Not (exactObservableRecoverable (toObservationMachine m)) := by
  exact
    not_exact_observable_recoverable_of_unbounded_observation_support_family
      (oracle_support_family_implies_unbounded_observation_support_family hfamily)

end ObfuscationMath.Theorems.OracleImpossibility
