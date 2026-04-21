import ObfuscationMath.Theorems.ObservableMinimizationCoarsest
import ObfuscationMath.Theorems.ObservableMinimizationComplexity
import ObfuscationMath.Theorems.ObservableMinimizationFixedPoint
import ObfuscationMath.Theorems.ObservableTraceQuotient

namespace ObfuscationMath.Theorems.ObservableFeatureBasisCompletion

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableMinimizationCoarsest
open ObfuscationMath.Theorems.ObservableMinimizationComplexity
open ObfuscationMath.Theorems.ObservableMinimizationFixedPoint
open ObfuscationMath.Theorems.ObservableTraceQuotient

/--
`FeatureBasisSufficient target basis` means that the true target quotient can be
obtained by further splitting the chosen basis partition. In other words, the
basis does not force any distinction that the target quotient would later need
to merge back together.
-/
def FeatureBasisSufficient
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (target basis : ObservablePartition fg) : Prop :=
  PartitionRefines basis target

theorem feature_basis_sufficient_refines_iterates
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (n : Nat)
    {target basis : ObservablePartition fg}
    (htarget : StablePartition target)
    (hbasis : FeatureBasisSufficient target basis) :
    PartitionRefines (iterateRefinement n basis) target := by
  exact
    stable_partition_refines_iterateRefinement
      (n := n)
      (p := basis)
      (q := target)
      htarget
      hbasis

theorem feature_basis_sufficient_sameRelation_of_coarsest_stable_if_iterate_stable
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (n : Nat)
    {target basis : ObservablePartition fg}
    (htarget : CoarsestStablePartition target)
    (hbasis : FeatureBasisSufficient target basis)
    (hstable : StablePartition (iterateRefinement n basis)) :
    SamePartitionRelation (iterateRefinement n basis) target := by
  exact
    samePartitionRelation_of_mutualRefinement
      (feature_basis_sufficient_refines_iterates
        (n := n)
        (target := target)
        (basis := basis)
        htarget.1
        hbasis)
      (htarget.2 _ hstable)

theorem feature_basis_sufficient_sameRelation_within_pairCount
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {target basis : ObservablePartition fg}
    [DecidableEq basis.Class]
    (htarget : CoarsestStablePartition target)
    (hbasis : FeatureBasisSufficient target basis) :
    Exists fun rounds =>
      rounds <= sameClassPairCount basis /\
      SamePartitionRelation (iterateRefinement rounds basis) target := by
  rcases exists_stable_iterateRefinement_within_pairCount (p := basis) with
    ⟨rounds, hrounds, hstable⟩
  exact
    ⟨rounds, hrounds,
      feature_basis_sufficient_sameRelation_of_coarsest_stable_if_iterate_stable
        (n := rounds)
        (target := target)
        (basis := basis)
        htarget
        hbasis
        hstable⟩

theorem feature_basis_sufficient_sameRelation_within_quadratic_rounds
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {target basis : ObservablePartition fg}
    [DecidableEq basis.Class]
    (htarget : CoarsestStablePartition target)
    (hbasis : FeatureBasisSufficient target basis) :
    SamePartitionRelation
      (iterateRefinement (fg.nodes.length * fg.nodes.length) basis)
      target := by
  rcases exists_stable_iterateRefinement_within_pairCount (p := basis) with
    ⟨rounds, hrounds, hstable⟩
  have hsquare : rounds <= fg.nodes.length * fg.nodes.length := by
    exact Nat.le_trans hrounds (sameClassPairCount_le_square (p := basis))
  let extra := fg.nodes.length * fg.nodes.length - rounds
  have hsameStable :
      SamePartitionRelation
        (iterateRefinement rounds basis)
        (iterateRefinement extra (iterateRefinement rounds basis)) := by
    exact
      iterateRefinement_sameRelation_of_stable
        (n := extra)
        (p := iterateRefinement rounds basis)
        hstable
  have hsameTarget :
      SamePartitionRelation (iterateRefinement rounds basis) target :=
    feature_basis_sufficient_sameRelation_of_coarsest_stable_if_iterate_stable
      (n := rounds)
      (target := target)
      (basis := basis)
      htarget
      hbasis
      hstable
  have hrewrite :
      iterateRefinement (fg.nodes.length * fg.nodes.length) basis =
        iterateRefinement extra (iterateRefinement rounds basis) := by
    have hsum :
        rounds + extra = fg.nodes.length * fg.nodes.length := by
      exact Nat.add_sub_of_le hsquare
    rw [← hsum]
    exact iterateRefinement_add rounds extra basis
  intro s1 s2
  rw [hrewrite]
  exact
    (samePartitionRelation_trans
      (samePartitionRelation_symm hsameStable)
      hsameTarget) s1 s2

theorem feature_basis_sufficient_finds_trace_quotient_if_iterate_stable
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (n : Nat)
    {target basis : ObservablePartition fg}
    [DecidableEq target.Class]
    (htarget : TraceQuotientPartition target)
    (hbasis : FeatureBasisSufficient target basis)
    (hstable : StablePartition (iterateRefinement n basis)) :
    SamePartitionRelation (iterateRefinement n basis) target := by
  exact
    feature_basis_sufficient_sameRelation_of_coarsest_stable_if_iterate_stable
      (n := n)
      (target := target)
      (basis := basis)
      (trace_quotient_partition_is_coarsest target htarget)
      hbasis
      hstable

theorem feature_basis_sufficient_finds_trace_quotient_within_pairCount
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {target basis : ObservablePartition fg}
    [DecidableEq target.Class]
    [DecidableEq basis.Class]
    (htarget : TraceQuotientPartition target)
    (hbasis : FeatureBasisSufficient target basis) :
    Exists fun rounds =>
      rounds <= sameClassPairCount basis /\
      SamePartitionRelation (iterateRefinement rounds basis) target := by
  exact
    feature_basis_sufficient_sameRelation_within_pairCount
      (target := target)
      (basis := basis)
      (trace_quotient_partition_is_coarsest target htarget)
      hbasis

theorem feature_basis_sufficient_finds_trace_quotient_within_quadratic_rounds
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {target basis : ObservablePartition fg}
    [DecidableEq target.Class]
    [DecidableEq basis.Class]
    (htarget : TraceQuotientPartition target)
    (hbasis : FeatureBasisSufficient target basis) :
    SamePartitionRelation
      (iterateRefinement (fg.nodes.length * fg.nodes.length) basis)
      target := by
  exact
    feature_basis_sufficient_sameRelation_within_quadratic_rounds
      (target := target)
      (basis := basis)
      (trace_quotient_partition_is_coarsest target htarget)
      hbasis

end ObfuscationMath.Theorems.ObservableFeatureBasisCompletion
