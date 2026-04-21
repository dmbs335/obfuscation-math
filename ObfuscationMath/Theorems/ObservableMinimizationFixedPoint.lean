import ObfuscationMath.Core.ObservableMinimization

namespace ObfuscationMath.Theorems.ObservableMinimizationFixedPoint

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Core.ObservableMinimization

private theorem refinedSignature_eq_of_signature_eq
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (hstable : StablePartition p)
    {succs1 succs2 : List (Prod vis alpha)}
    (hsig :
      succs1.map (fun observation => (observation.1, p.classOf observation.2)) =
        succs2.map (fun observation => (observation.1, p.classOf observation.2))) :
    succs1.map (fun observation => (observation.1, (refinePartition p).classOf observation.2)) =
      succs2.map (fun observation => (observation.1, (refinePartition p).classOf observation.2)) := by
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
              (act1, p.classOf dst1) = (act2, p.classOf dst2) /\
                as.map (fun observation => (observation.1, p.classOf observation.2)) =
                  bs.map (fun observation => (observation.1, p.classOf observation.2)) := by
            simpa using hsig
          rcases hcons with ⟨hhead, htail⟩
          rcases Prod.mk.inj hhead with ⟨hact, hclass⟩
          have hdst : partitionSignature p dst1 = partitionSignature p dst2 := hstable hclass
          have htailRefined :
              as.map (fun observation => (observation.1, (refinePartition p).classOf observation.2)) =
                bs.map (fun observation => (observation.1, (refinePartition p).classOf observation.2)) :=
            ih htail
          change
            (act1, (refinePartition p).classOf dst1) ::
                as.map (fun observation => (observation.1, (refinePartition p).classOf observation.2)) =
              (act2, (refinePartition p).classOf dst2) ::
                bs.map (fun observation => (observation.1, (refinePartition p).classOf observation.2))
          have hrefinedHead :
              (act1, (refinePartition p).classOf dst1) =
                (act2, (refinePartition p).classOf dst2) := by
            simp [refinePartition, hact, hclass, hdst]
          simpa [hrefinedHead] using htailRefined

theorem stable_refinePartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (hstable : StablePartition p) :
    StablePartition (refinePartition p) := by
  intro s1 s2 h
  have hsplit := refinePartition_eq_implies p h
  simpa [partitionSignature] using
    refinedSignature_eq_of_signature_eq p hstable hsplit.2

theorem stablePartition_iff_refinement_fixedPoint
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) :
    StablePartition p <-> SamePartitionRelation p (refinePartition p) := by
  constructor
  · intro hstable s1 s2
    constructor
    · intro hclass
      simp [refinePartition, hclass, hstable hclass]
    · intro hclass
      exact (refinePartition_eq_implies p hclass).1
  · intro hfixed
    intro s1 s2 hclass
    have hrefined : (refinePartition p).classOf s1 = (refinePartition p).classOf s2 :=
      (hfixed s1 s2).1 hclass
    exact (refinePartition_eq_implies p hrefined).2

theorem iterateRefinement_stable_of_stable
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (n : Nat)
    {p : ObservablePartition fg}
    (hstable : StablePartition p) :
    StablePartition (iterateRefinement n p) := by
  induction n generalizing p with
  | zero =>
      intro s1 s2 h
      exact hstable h
  | succ n ih =>
      dsimp [iterateRefinement]
      exact ih (p := refinePartition p) (hstable := stable_refinePartition hstable)

theorem iterateRefinement_sameRelation_of_stable
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (n : Nat)
    {p : ObservablePartition fg}
    (hstable : StablePartition p) :
    SamePartitionRelation p (iterateRefinement n p) := by
  induction n generalizing p with
  | zero =>
      simpa [iterateRefinement] using samePartitionRelation_refl p
  | succ n ih =>
      have hstep : SamePartitionRelation p (refinePartition p) :=
        (stablePartition_iff_refinement_fixedPoint p).1 hstable
      have htail : SamePartitionRelation (refinePartition p) (iterateRefinement n (refinePartition p)) :=
        ih (p := refinePartition p) (stable_refinePartition hstable)
      exact samePartitionRelation_trans hstep htail

end ObfuscationMath.Theorems.ObservableMinimizationFixedPoint
