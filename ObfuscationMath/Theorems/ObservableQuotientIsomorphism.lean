import ObfuscationMath.Theorems.ObservableTraceQuotient
import ObfuscationMath.Theorems.ObservableQuotientMinimization

namespace ObfuscationMath.Theorems.ObservableQuotientIsomorphism

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Theorems.ObservableMinimizationCorrectness
open ObfuscationMath.Theorems.ObservableTraceQuotient
open ObfuscationMath.Theorems.ObservableQuotientMinimization

def RealizedClass
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) :=
  { cls : p.Class // List.Mem cls (partitionClasses p) }

theorem realizedClass_mem
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (cls : RealizedClass p) :
    List.Mem cls.1 (partitionClasses p) :=
  cls.2

noncomputable def realizedClassWitness
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (cls : RealizedClass p) : alpha :=
  Classical.choose (List.mem_map.mp cls.2)

theorem realizedClassWitness_exact
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (cls : RealizedClass p) :
    p.classOf (realizedClassWitness cls) = cls.1 := by
  exact (Classical.choose_spec (List.mem_map.mp cls.2)).2

noncomputable def realizedClassTransfer
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (_hrel : SamePartitionRelation p q) :
    RealizedClass p -> RealizedClass q :=
  fun cls =>
    let witness := realizedClassWitness cls
    ⟨q.classOf witness, partitionClass_mem q witness⟩

theorem realizedClassTransfer_exact
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (hrel : SamePartitionRelation p q)
    (cls : RealizedClass p)
    {s : alpha}
    (hs : p.classOf s = cls.1) :
    (realizedClassTransfer hrel cls).1 = q.classOf s := by
  have hw : p.classOf (realizedClassWitness cls) = p.classOf s := by
    calc
      p.classOf (realizedClassWitness cls) = cls.1 := realizedClassWitness_exact cls
      _ = p.classOf s := hs.symm
  exact (hrel (realizedClassWitness cls) s).1 hw

theorem realizedClassTransfer_left_inv
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (hrel : SamePartitionRelation p q) :
    forall cls : RealizedClass p,
      realizedClassTransfer (samePartitionRelation_symm hrel)
          (realizedClassTransfer hrel cls) = cls := by
  intro cls
  apply Subtype.ext
  have hq :
      q.classOf (realizedClassWitness (realizedClassTransfer hrel cls)) =
        (realizedClassTransfer hrel cls).1 :=
    realizedClassWitness_exact (realizedClassTransfer hrel cls)
  have hp :
      p.classOf (realizedClassWitness (realizedClassTransfer hrel cls)) = cls.1 := by
    have hpw :
        p.classOf (realizedClassWitness (realizedClassTransfer hrel cls)) =
          p.classOf (realizedClassWitness cls) :=
      (hrel (realizedClassWitness (realizedClassTransfer hrel cls))
        (realizedClassWitness cls)).2
        (by
          calc
            q.classOf (realizedClassWitness (realizedClassTransfer hrel cls)) =
                (realizedClassTransfer hrel cls).1 := hq
            _ = q.classOf (realizedClassWitness cls) := by
                  rfl)
    calc
      p.classOf (realizedClassWitness (realizedClassTransfer hrel cls)) =
          p.classOf (realizedClassWitness cls) := hpw
      _ = cls.1 := realizedClassWitness_exact cls
  exact hp

theorem realizedClassTransfer_right_inv
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (hrel : SamePartitionRelation p q) :
    forall cls : RealizedClass q,
      realizedClassTransfer hrel
          (realizedClassTransfer (samePartitionRelation_symm hrel) cls) = cls := by
  intro cls
  apply Subtype.ext
  have hp :
      p.classOf (realizedClassWitness (realizedClassTransfer (samePartitionRelation_symm hrel) cls)) =
        (realizedClassTransfer (samePartitionRelation_symm hrel) cls).1 :=
    realizedClassWitness_exact (realizedClassTransfer (samePartitionRelation_symm hrel) cls)
  have hq :
      q.classOf (realizedClassWitness (realizedClassTransfer (samePartitionRelation_symm hrel) cls)) = cls.1 := by
    have hqw :
        q.classOf (realizedClassWitness (realizedClassTransfer (samePartitionRelation_symm hrel) cls)) =
          q.classOf (realizedClassWitness cls) :=
      (hrel (realizedClassWitness (realizedClassTransfer (samePartitionRelation_symm hrel) cls))
        (realizedClassWitness cls)).1
        (by
          calc
            p.classOf (realizedClassWitness (realizedClassTransfer (samePartitionRelation_symm hrel) cls)) =
                (realizedClassTransfer (samePartitionRelation_symm hrel) cls).1 := hp
            _ = p.classOf (realizedClassWitness cls) := by
                  rfl)
    calc
      q.classOf (realizedClassWitness (realizedClassTransfer (samePartitionRelation_symm hrel) cls)) =
          q.classOf (realizedClassWitness cls) := hqw
      _ = cls.1 := realizedClassWitness_exact cls
  exact hq

structure RealizedStableGraphIsomorphism
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p q : ObservablePartition fg)
    (hp : StablePartition p)
    (hq : StablePartition q)
    [DecidableEq p.Class]
    [DecidableEq q.Class] where
  toFun : RealizedClass p -> RealizedClass q
  invFun : RealizedClass q -> RealizedClass p
  left_inv : forall cls, invFun (toFun cls) = cls
  right_inv : forall cls, toFun (invFun cls) = cls
  edge_iff :
    forall (src : RealizedClass p) (act : vis) (dst : RealizedClass p),
      observableGraphHasEdge (stablePartitionGraph p hp) src.1 act dst.1 <->
        observableGraphHasEdge (stablePartitionGraph q hq) (toFun src).1 act (toFun dst).1

noncomputable def same_relation_stable_partitions_are_isomorphic
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (hp : StablePartition p)
    (hq : StablePartition q)
    [DecidableEq p.Class]
    [DecidableEq q.Class]
    (hrel : SamePartitionRelation p q) :
    RealizedStableGraphIsomorphism p q hp hq where
  toFun := realizedClassTransfer hrel
  invFun := realizedClassTransfer (samePartitionRelation_symm hrel)
  left_inv := realizedClassTransfer_left_inv hrel
  right_inv := realizedClassTransfer_right_inv hrel
  edge_iff := by
    intro src act dst
    constructor
    · intro hedge
      have hsem :
          semanticQuotientEdge (stablePartitionQuotient p hp) src.1 act dst.1 := by
        exact (quotient_graph_exact (stablePartitionQuotient p hp) src.1 act dst.1).1 hedge
      rcases hsem with ⟨s, t, hs, hstep, ht⟩
      have hsrc :
          q.classOf s = (realizedClassTransfer hrel src).1 := by
        symm
        exact realizedClassTransfer_exact hrel src hs
      have hdst :
          q.classOf t = (realizedClassTransfer hrel dst).1 := by
        symm
        exact realizedClassTransfer_exact hrel dst ht
      have hsemQ :
          semanticQuotientEdge (stablePartitionQuotient q hq)
            (realizedClassTransfer hrel src).1 act (realizedClassTransfer hrel dst).1 := by
        exact ⟨s, t, hsrc, hstep, hdst⟩
      exact (quotient_graph_exact (stablePartitionQuotient q hq)
        (realizedClassTransfer hrel src).1 act (realizedClassTransfer hrel dst).1).2 hsemQ
    · intro hedge
      have hsem :
          semanticQuotientEdge (stablePartitionQuotient q hq)
            (realizedClassTransfer hrel src).1 act (realizedClassTransfer hrel dst).1 := by
        exact (quotient_graph_exact (stablePartitionQuotient q hq)
          (realizedClassTransfer hrel src).1 act (realizedClassTransfer hrel dst).1).1 hedge
      rcases hsem with ⟨s, t, hs, hstep, ht⟩
      have hsrc :
          p.classOf s = src.1 := by
        have hpw :
            p.classOf s = p.classOf (realizedClassWitness src) :=
          (hrel s (realizedClassWitness src)).2
            (by
              calc
                q.classOf s = (realizedClassTransfer hrel src).1 := hs
                _ = q.classOf (realizedClassWitness src) := by rfl)
        calc
          p.classOf s = p.classOf (realizedClassWitness src) := hpw
          _ = src.1 := realizedClassWitness_exact src
      have hdst :
          p.classOf t = dst.1 := by
        have hpw :
            p.classOf t = p.classOf (realizedClassWitness dst) :=
          (hrel t (realizedClassWitness dst)).2
            (by
              calc
                q.classOf t = (realizedClassTransfer hrel dst).1 := ht
                _ = q.classOf (realizedClassWitness dst) := by rfl)
        calc
          p.classOf t = p.classOf (realizedClassWitness dst) := hpw
          _ = dst.1 := realizedClassWitness_exact dst
      have hsemP :
          semanticQuotientEdge (stablePartitionQuotient p hp) src.1 act dst.1 := by
        exact ⟨s, t, hsrc, hstep, hdst⟩
      exact (quotient_graph_exact (stablePartitionQuotient p hp) src.1 act dst.1).2 hsemP

noncomputable def trace_quotient_partitions_are_isomorphic
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    [DecidableEq p.Class]
    [DecidableEq q.Class]
    (hp : TraceQuotientPartition p)
    (hq : TraceQuotientPartition q) :
    RealizedStableGraphIsomorphism p q hp.1 hq.1 := by
  exact same_relation_stable_partitions_are_isomorphic hp.1 hq.1
    (trace_quotient_partition_unique hp hq)

end ObfuscationMath.Theorems.ObservableQuotientIsomorphism
