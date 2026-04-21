import ObfuscationMath.Theorems.ObservableMinimizationFixedPoint

namespace ObfuscationMath.Theorems.ObservableMinimizationComplexity

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableMinimizationFixedPoint

def nodePairsFrom
    {alpha : Type}
    [DecidableEq alpha]
    (left right : List alpha) : List (Prod alpha alpha) :=
  left.bind fun src =>
    right.map fun dst => (src, dst)

theorem nodePairsFrom_length
    {alpha : Type}
    [DecidableEq alpha]
    (left right : List alpha) :
    (nodePairsFrom left right).length = left.length * right.length := by
  induction left with
  | nil =>
      simp [nodePairsFrom]
  | cons src rest ih =>
      unfold nodePairsFrom
      simpa [ih, Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

def nodePairList
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis) : List (Prod alpha alpha) :=
  nodePairsFrom fg.nodes fg.nodes

def sameClassPairPred
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class] :
    Prod alpha alpha -> Bool :=
  fun pair => decide (p.classOf pair.1 = p.classOf pair.2)

def sameClassPairList
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class] : List (Prod alpha alpha) :=
  (nodePairList fg).filter (sameClassPairPred p)

def sameClassPairCount
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class] : Nat :=
  (sameClassPairList p).length

instance refinePartitionClassDecidableEq
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class] :
    DecidableEq (refinePartition p).Class := by
  unfold refinePartition
  infer_instance

instance oneClassPartitionClassDecidableEq
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis) :
    DecidableEq (oneClassPartition fg).Class := by
  unfold oneClassPartition
  infer_instance

theorem iterateRefinement_add
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (m n : Nat)
    (p : ObservablePartition fg) :
    iterateRefinement (m + n) p =
      iterateRefinement n (iterateRefinement m p) := by
  induction m generalizing p with
  | zero =>
      simp [iterateRefinement]
  | succ m ih =>
      simpa [Nat.succ_add, iterateRefinement] using
        (ih (p := refinePartition p))

theorem sameClassPairCount_le_square
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class] :
    sameClassPairCount p <= fg.nodes.length * fg.nodes.length := by
  unfold sameClassPairCount sameClassPairList sameClassPairPred nodePairList
  calc
    List.length
        (List.filter
          (fun pair => decide (p.classOf pair.1 = p.classOf pair.2))
          (nodePairsFrom fg.nodes fg.nodes))
      <= List.length (nodePairsFrom fg.nodes fg.nodes) := by
        exact List.length_filter_le _ _
    _ = fg.nodes.length * fg.nodes.length := by
        simpa using nodePairsFrom_length fg.nodes fg.nodes

theorem sameClassPairPred_refine_true_implies
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class]
    {pair : Prod alpha alpha} :
    sameClassPairPred (refinePartition p) pair = true ->
      sameClassPairPred p pair = true := by
  cases pair with
  | mk s1 s2 =>
      intro hrefined
      have hEq : (refinePartition p).classOf s1 = (refinePartition p).classOf s2 := by
        exact of_decide_eq_true hrefined
      exact decide_eq_true ((refinePartition_eq_implies p hEq).1)

theorem unstable_refinePartition_separates_pair
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class]
    (hunstable : Not (StablePartition p)) :
    Exists fun pair : Prod alpha alpha =>
      p.classOf pair.1 = p.classOf pair.2 /\
      Ne ((refinePartition p).classOf pair.1) ((refinePartition p).classOf pair.2) := by
  let _ :
      Decidable
        (Exists fun pair : Prod alpha alpha =>
          p.classOf pair.1 = p.classOf pair.2 /\
          Ne ((refinePartition p).classOf pair.1) ((refinePartition p).classOf pair.2)) :=
    Classical.propDecidable _
  exact
    if hexists :
        Exists fun pair : Prod alpha alpha =>
          p.classOf pair.1 = p.classOf pair.2 /\
          Ne ((refinePartition p).classOf pair.1) ((refinePartition p).classOf pair.2)
    then
      hexists
    else
      let hsame : SamePartitionRelation p (refinePartition p) := by
        intro s1 s2
        apply Iff.intro
        · intro hp
          by_cases hrefine :
              (refinePartition p).classOf s1 = (refinePartition p).classOf s2
          · exact hrefine
          · exact False.elim (hexists (Exists.intro (s1, s2) (And.intro hp hrefine)))
        · intro hrefine
          exact refinePartition_refines p hrefine
      False.elim (hunstable ((stablePartition_iff_refinement_fixedPoint p).2 hsame))

theorem sameClassPairCount_strict_drop_of_unstable
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class]
    (hunstable : Not (StablePartition p)) :
    sameClassPairCount (refinePartition p) < sameClassPairCount p := by
  have hfilterEq :
      sameClassPairCount (refinePartition p) =
        List.length
          ((sameClassPairList p).filter (sameClassPairPred (refinePartition p))) := by
    unfold sameClassPairCount sameClassPairList
    rw [List.filter_filter]
    congr
    funext pair
    cases hrefined : sameClassPairPred (refinePartition p) pair <;> simp [hrefined]
    have hcoarse : sameClassPairPred p pair = true :=
      sameClassPairPred_refine_true_implies p hrefined
    simp [hrefined, hcoarse]
  rcases unstable_refinePartition_separates_pair p hunstable with
    ⟨pair, hpairCoarse, hpairRefined⟩
  have hpairMem :
      pair ∈ sameClassPairList p := by
    cases pair with
    | mk s1 s2 =>
        apply List.mem_filter.mpr
        refine And.intro ?_ ?_
        · unfold nodePairList
          exact
            List.mem_bind_of_mem (fg.node_mem s1)
              (List.mem_map.2 (Exists.intro s2 (And.intro (fg.node_mem s2) rfl)))
        · simpa [sameClassPairPred, hpairCoarse]
  have hpairFilteredOut :
      Not (sameClassPairPred (refinePartition p) pair) := by
    simpa [sameClassPairPred] using hpairRefined
  have hltFilter :
      List.length ((sameClassPairList p).filter (sameClassPairPred (refinePartition p))) <
        List.length (sameClassPairList p) := by
    exact
      (List.length_filter_lt_length_iff_exists
        (p := sameClassPairPred (refinePartition p))
        (l := sameClassPairList p)).2
        (Exists.intro pair (And.intro hpairMem hpairFilteredOut))
  calc
    sameClassPairCount (refinePartition p)
      = List.length
          ((sameClassPairList p).filter (sameClassPairPred (refinePartition p))) := hfilterEq
    _ < List.length (sameClassPairList p) := hltFilter
    _ = sameClassPairCount p := rfl

theorem exists_stable_iterateRefinement_within_pairCount
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class] :
    Exists fun rounds =>
      rounds <= sameClassPairCount p /\
      StablePartition (iterateRefinement rounds p) := by
  let P : Nat -> Prop := fun n =>
    forall (q : ObservablePartition fg), forall _inst : DecidableEq q.Class,
      sameClassPairCount q = n ->
        Exists fun rounds =>
          rounds <= sameClassPairCount q /\
          StablePartition (iterateRefinement rounds q)
  have hmain : forall n : Nat, P n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro q _ hqcount
        let _ : Decidable (StablePartition q) := Classical.propDecidable _
        exact
          if hstable : StablePartition q then
            let hstable0 : StablePartition (iterateRefinement 0 q) := by
              intro s1 s2 hclass
              simpa [iterateRefinement] using hstable hclass
            Exists.intro 0
              (And.intro
                (by simp [hqcount])
                hstable0)
          else
            let hdrop :
                sameClassPairCount (refinePartition q) < sameClassPairCount q :=
              sameClassPairCount_strict_drop_of_unstable q hstable
            let hlt :
                sameClassPairCount (refinePartition q) < n := by
              simpa [hqcount] using hdrop
            let recResult :=
              ih (sameClassPairCount (refinePartition q))
                hlt
                (refinePartition q)
                inferInstance
                rfl
            match recResult with
            | Exists.intro rounds hrest =>
                let hstableNext :
                    StablePartition (iterateRefinement (rounds + 1) q) := by
                  intro s1 s2 hclass
                  simpa [iterateRefinement] using hrest.2 hclass
                Exists.intro (rounds + 1)
                  (And.intro
                    (by
                      show rounds + 1 <= sameClassPairCount q
                      have hbound1 :
                          rounds + 1 <= sameClassPairCount (refinePartition q) + 1 :=
                        Nat.succ_le_succ hrest.1
                      have hbound2 :
                          sameClassPairCount (refinePartition q) + 1 <= n :=
                        Nat.succ_le_of_lt hlt
                      have hbound : rounds + 1 <= n :=
                        Nat.le_trans hbound1 hbound2
                      simpa [hqcount] using hbound)
                    hstableNext)
  exact hmain (sameClassPairCount p) p inferInstance rfl

theorem exists_stable_iterateRefinement_within_quadratic_rounds
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis) :
    Exists fun rounds =>
      rounds <= fg.nodes.length * fg.nodes.length /\
      StablePartition (iterateRefinement rounds (oneClassPartition fg)) := by
  rcases exists_stable_iterateRefinement_within_pairCount (p := oneClassPartition fg) with
    ⟨rounds, hrounds, hstable⟩
  exact
    Exists.intro rounds
      (And.intro
        (Nat.le_trans hrounds (sameClassPairCount_le_square (p := oneClassPartition fg)))
        hstable)

theorem quadratic_round_refinement_stable
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis) :
    StablePartition
      (iterateRefinement (fg.nodes.length * fg.nodes.length) (oneClassPartition fg)) := by
  rcases exists_stable_iterateRefinement_within_quadratic_rounds fg with
    ⟨rounds, hrounds, hstable⟩
  have hstableExtra :
      StablePartition
        (iterateRefinement (fg.nodes.length * fg.nodes.length - rounds)
          (iterateRefinement rounds (oneClassPartition fg))) := by
    intro s1 s2 hclass
    exact
      (iterateRefinement_stable_of_stable
        (fg.nodes.length * fg.nodes.length - rounds)
        (p := iterateRefinement rounds (oneClassPartition fg))
        hstable) hclass
  have hadd :
      iterateRefinement (rounds + (fg.nodes.length * fg.nodes.length - rounds))
          (oneClassPartition fg) =
        iterateRefinement (fg.nodes.length * fg.nodes.length - rounds)
          (iterateRefinement rounds (oneClassPartition fg)) := by
    exact
      iterateRefinement_add
        rounds
        (fg.nodes.length * fg.nodes.length - rounds)
        (oneClassPartition fg)
  have hsum :
      rounds + (fg.nodes.length * fg.nodes.length - rounds) =
        fg.nodes.length * fg.nodes.length := by
    exact Nat.add_sub_of_le hrounds
  have hrewrite :
      iterateRefinement (fg.nodes.length * fg.nodes.length) (oneClassPartition fg) =
        iterateRefinement (fg.nodes.length * fg.nodes.length - rounds)
          (iterateRefinement rounds (oneClassPartition fg)) := by
    calc
      iterateRefinement (fg.nodes.length * fg.nodes.length) (oneClassPartition fg)
        = iterateRefinement (rounds + (fg.nodes.length * fg.nodes.length - rounds))
            (oneClassPartition fg) := by rw [hsum]
      _ =
          iterateRefinement (fg.nodes.length * fg.nodes.length - rounds)
            (iterateRefinement rounds (oneClassPartition fg)) := hadd
  rw [hrewrite]
  intro s1 s2 hclass
  exact hstableExtra hclass

end ObfuscationMath.Theorems.ObservableMinimizationComplexity
