import ObfuscationMath.Theorems.ObservableQuotientIsomorphism

namespace ObfuscationMath.Theorems.ObservableQuotientFactor

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Theorems.ObservableMinimizationCorrectness
open ObfuscationMath.Theorems.ObservableMinimizationCoarsest
open ObfuscationMath.Theorems.ObservableQuotientIsomorphism

structure RealizedStableGraphHomomorphism
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p q : ObservablePartition fg)
    (hp : StablePartition p)
    (hq : StablePartition q)
    [DecidableEq p.Class]
    [DecidableEq q.Class] where
  toFun : RealizedClass q -> RealizedClass p
  surjective : forall cls : RealizedClass p, Exists fun src => toFun src = cls
  edge_preserving :
    forall (src : RealizedClass q) (act : vis) (dst : RealizedClass q),
      observableGraphHasEdge (stablePartitionGraph q hq) src.1 act dst.1 ->
        observableGraphHasEdge (stablePartitionGraph p hp) (toFun src).1 act (toFun dst).1

noncomputable def realizedClassCollapse
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (_hrefine : PartitionRefines p q) :
    RealizedClass q -> RealizedClass p :=
  fun cls =>
    let witness := realizedClassWitness cls
    Subtype.mk (p.classOf witness) (partitionClass_mem p witness)

theorem realizedClassCollapse_exact
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (hrefine : PartitionRefines p q)
    (cls : RealizedClass q)
    {s : alpha}
    (hs : q.classOf s = cls.1) :
    (realizedClassCollapse hrefine cls).1 = p.classOf s := by
  have hq :
      q.classOf (realizedClassWitness cls) = q.classOf s := by
    calc
      q.classOf (realizedClassWitness cls) = cls.1 := realizedClassWitness_exact cls
      _ = q.classOf s := hs.symm
  exact hrefine hq

theorem realizedClassCollapse_surjective
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (hrefine : PartitionRefines p q) :
    forall cls : RealizedClass p,
      Exists fun src : RealizedClass q =>
        realizedClassCollapse hrefine src = cls := by
  intro cls
  let witness := realizedClassWitness cls
  refine Exists.intro (Subtype.mk (q.classOf witness) (partitionClass_mem q witness)) ?_
  apply Subtype.ext
  calc
    (realizedClassCollapse hrefine
        (Subtype.mk (q.classOf witness) (partitionClass_mem q witness))).1 =
        p.classOf witness :=
      realizedClassCollapse_exact (hrefine := hrefine)
        (cls := Subtype.mk (q.classOf witness) (partitionClass_mem q witness))
        (s := witness)
        rfl
    _ = cls.1 := realizedClassWitness_exact cls

noncomputable def refinement_stable_partitions_factor
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (hp : StablePartition p)
    (hq : StablePartition q)
    [DecidableEq p.Class]
    [DecidableEq q.Class]
    (hrefine : PartitionRefines p q) :
    RealizedStableGraphHomomorphism p q hp hq where
  toFun := realizedClassCollapse hrefine
  surjective := realizedClassCollapse_surjective hrefine
  edge_preserving := by
    intro src act dst hedge
    have hsem :
        semanticQuotientEdge (stablePartitionQuotient q hq) src.1 act dst.1 := by
      exact (quotient_graph_exact (stablePartitionQuotient q hq) src.1 act dst.1).1 hedge
    rcases hsem with ⟨s, t, hs, hstep, ht⟩
    have hsrc :
        p.classOf s = (realizedClassCollapse hrefine src).1 := by
      symm
      exact realizedClassCollapse_exact hrefine src hs
    have hdst :
        p.classOf t = (realizedClassCollapse hrefine dst).1 := by
      symm
      exact realizedClassCollapse_exact hrefine dst ht
    have hsemP :
        semanticQuotientEdge (stablePartitionQuotient p hp)
          (realizedClassCollapse hrefine src).1 act (realizedClassCollapse hrefine dst).1 := by
      exact Exists.intro s (Exists.intro t (And.intro hsrc (And.intro hstep hdst)))
    exact (quotient_graph_exact (stablePartitionQuotient p hp)
      (realizedClassCollapse hrefine src).1 act (realizedClassCollapse hrefine dst).1).2 hsemP

noncomputable def stable_partition_factors_through_coarsest
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (hp : CoarsestStablePartition p)
    (hq : StablePartition q)
    [DecidableEq p.Class]
    [DecidableEq q.Class] :
    RealizedStableGraphHomomorphism p q hp.1 hq :=
  refinement_stable_partitions_factor hp.1 hq (hp.2 q hq)

noncomputable def stable_partition_factors_through_minimizationCandidate
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis)
    (hmin : StablePartition (minimizationCandidate fg))
    {q : ObservablePartition fg}
    (hq : StablePartition q)
    [DecidableEq (minimizationCandidate fg).Class]
    [DecidableEq q.Class] :
    RealizedStableGraphHomomorphism (minimizationCandidate fg) q hmin hq :=
  refinement_stable_partitions_factor hmin hq
    (stable_partition_refines_minimizationCandidate q hq)

end ObfuscationMath.Theorems.ObservableQuotientFactor
