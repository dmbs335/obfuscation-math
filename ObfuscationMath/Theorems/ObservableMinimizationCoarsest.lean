import ObfuscationMath.Theorems.ObservableMinimizationFixedPoint

namespace ObfuscationMath.Theorems.ObservableMinimizationCoarsest

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableMinimizationFixedPoint

private theorem coarseSignature_eq_of_fineSignature_eq
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p q : ObservablePartition fg)
    (hrefine : PartitionRefines p q)
    {succs1 succs2 : List (Prod vis alpha)}
    (hsig :
      succs1.map (fun observation => (observation.1, q.classOf observation.2)) =
        succs2.map (fun observation => (observation.1, q.classOf observation.2))) :
    succs1.map (fun observation => (observation.1, p.classOf observation.2)) =
      succs2.map (fun observation => (observation.1, p.classOf observation.2)) := by
  induction succs1 generalizing succs2 with
  | nil =>
      cases succs2 with
      | nil =>
          rfl
      | cons b bs =>
          simp at hsig
  | cons a as ih =>
      cases succs2 with
      | nil =>
          simp at hsig
      | cons b bs =>
          rcases a with ⟨act1, dst1⟩
          rcases b with ⟨act2, dst2⟩
          have hcons :
              (act1, q.classOf dst1) = (act2, q.classOf dst2) /\
                as.map (fun observation => (observation.1, q.classOf observation.2)) =
                  bs.map (fun observation => (observation.1, q.classOf observation.2)) := by
            simpa using hsig
          rcases hcons with ⟨hhead, htail⟩
          rcases Prod.mk.inj hhead with ⟨hact, hclassq⟩
          have hclassp : p.classOf dst1 = p.classOf dst2 := hrefine hclassq
          have htailCoarse :
              as.map (fun observation => (observation.1, p.classOf observation.2)) =
                bs.map (fun observation => (observation.1, p.classOf observation.2)) :=
            ih htail
          simp [hact, hclassp, htailCoarse]

private theorem coarse_partitionSignature_eq_of_fine
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p q : ObservablePartition fg)
    (hrefine : PartitionRefines p q)
    {s1 s2 : alpha}
    (hsig : partitionSignature q s1 = partitionSignature q s2) :
    partitionSignature p s1 = partitionSignature p s2 := by
  unfold partitionSignature at *
  exact coarseSignature_eq_of_fineSignature_eq p q hrefine hsig

theorem stable_partition_refines_refinePartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (hqstable : StablePartition q)
    (hrefine : PartitionRefines p q) :
    PartitionRefines (refinePartition p) q := by
  intro s1 s2 hqclass
  have hpclass : p.classOf s1 = p.classOf s2 := hrefine hqclass
  have hpsig : partitionSignature p s1 = partitionSignature p s2 := by
    exact coarse_partitionSignature_eq_of_fine p q hrefine (hqstable hqclass)
  simp [refinePartition, hpclass, hpsig]

theorem stable_partition_refines_iterateRefinement
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (n : Nat)
    {p q : ObservablePartition fg}
    (hqstable : StablePartition q)
    (hrefine : PartitionRefines p q) :
    PartitionRefines (iterateRefinement n p) q := by
  revert p hrefine
  induction n with
  | zero =>
      intro p hrefine
      intro s1 s2 h
      exact hrefine h
  | succ n ih =>
      intro p hrefine
      have hnext : PartitionRefines (iterateRefinement n (refinePartition p)) q :=
        ih (p := refinePartition p)
          (hrefine := stable_partition_refines_refinePartition hqstable hrefine)
      intro s1 s2 h
      exact hnext (by simpa [iterateRefinement] using h)

theorem stable_partition_refines_minimizationCandidate
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (q : ObservablePartition fg)
    (hqstable : StablePartition q) :
    PartitionRefines (minimizationCandidate fg) q := by
  exact
    stable_partition_refines_iterateRefinement
      (n := fg.nodes.length)
      (p := oneClassPartition fg)
      (q := q)
      hqstable
      (oneClassPartition_coarsest q)

theorem minimizationCandidate_coarsest_if_stable
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis)
    (hstable : StablePartition (minimizationCandidate fg)) :
    CoarsestStablePartition (minimizationCandidate fg) := by
  constructor
  · exact hstable
  · intro q hqstable
    exact stable_partition_refines_minimizationCandidate q hqstable

theorem coarsest_stable_partition_unique
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg} :
    CoarsestStablePartition p ->
      CoarsestStablePartition q ->
      SamePartitionRelation p q := by
  intro hp hq
  exact samePartitionRelation_of_mutualRefinement
    (hp.2 q hq.1)
    (hq.2 p hp.1)

theorem minimizationCandidate_unique_up_to_sameRelation_if_stable
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis)
    (hstable : StablePartition (minimizationCandidate fg))
    {q : ObservablePartition fg}
    (hq : CoarsestStablePartition q) :
    SamePartitionRelation (minimizationCandidate fg) q := by
  exact coarsest_stable_partition_unique
    (minimizationCandidate_coarsest_if_stable fg hstable)
    hq

end ObfuscationMath.Theorems.ObservableMinimizationCoarsest
