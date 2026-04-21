import ObfuscationMath.Core.ObservableQuotient

namespace ObfuscationMath.Core.ObservableMinimization

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableQuotient

structure FiniteObservableGraph (alpha vis : Type) [DecidableEq alpha] [DecidableEq vis] where
  graph : ObservableGraph alpha vis
  nodes : List alpha
  node_mem : forall s : alpha, List.Mem s nodes

structure ObservablePartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis) where
  Class : Type
  classOf : alpha -> Class

def partitionClasses
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) : List p.Class :=
  fg.nodes.map p.classOf

theorem partitionClass_mem
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (s : alpha) :
    List.Mem (p.classOf s) (partitionClasses p) := by
  exact List.mem_map.mpr (Exists.intro s (And.intro (fg.node_mem s) rfl))

def partitionSignature
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    (s : alpha) : List (Prod vis p.Class) :=
  (graphSuccessors fg.graph s).map fun observation => (observation.1, p.classOf observation.2)

def StablePartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) : Prop :=
  forall {s1 s2},
    p.classOf s1 = p.classOf s2 ->
      partitionSignature p s1 = partitionSignature p s2

def PartitionRefines
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (coarse fine : ObservablePartition fg) : Prop :=
  forall {s1 s2},
    fine.classOf s1 = fine.classOf s2 ->
      coarse.classOf s1 = coarse.classOf s2

def SamePartitionRelation
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p q : ObservablePartition fg) : Prop :=
  forall s1 s2,
    p.classOf s1 = p.classOf s2 <->
      q.classOf s1 = q.classOf s2

theorem partitionRefines_refl
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) :
    PartitionRefines p p := by
  intro s1 s2 h
  exact h

theorem partitionRefines_trans
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q r : ObservablePartition fg} :
    PartitionRefines p q ->
      PartitionRefines q r ->
      PartitionRefines p r := by
  intro hpq hqr s1 s2 h
  exact hpq (hqr h)

theorem samePartitionRelation_refl
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) :
    SamePartitionRelation p p := by
  intro s1 s2
  rfl

theorem samePartitionRelation_symm
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg} :
    SamePartitionRelation p q ->
      SamePartitionRelation q p := by
  intro hpq s1 s2
  exact Iff.symm (hpq s1 s2)

theorem samePartitionRelation_trans
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q r : ObservablePartition fg} :
    SamePartitionRelation p q ->
      SamePartitionRelation q r ->
      SamePartitionRelation p r := by
  intro hpq hqr s1 s2
  constructor
  · intro h
    exact (hqr s1 s2).1 ((hpq s1 s2).1 h)
  · intro h
    exact (hpq s1 s2).2 ((hqr s1 s2).2 h)

theorem samePartitionRelation_of_mutualRefinement
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg} :
    PartitionRefines p q ->
      PartitionRefines q p ->
      SamePartitionRelation p q := by
  intro hpq hqp s1 s2
  constructor
  · intro h
    exact hqp h
  · intro h
    exact hpq h

def oneClassPartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis) : ObservablePartition fg where
  Class := Unit
  classOf := fun _ => ()

theorem oneClassPartition_coarsest
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) :
    PartitionRefines (oneClassPartition fg) p := by
  intro s1 s2 _
  rfl

def refinePartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) : ObservablePartition fg where
  Class := Prod p.Class (List (Prod vis p.Class))
  classOf := fun s => (p.classOf s, partitionSignature p s)

theorem refinePartition_eq_implies
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    {s1 s2 : alpha} :
    (refinePartition p).classOf s1 = (refinePartition p).classOf s2 ->
      p.classOf s1 = p.classOf s2 /\
      partitionSignature p s1 = partitionSignature p s2 := by
  intro h
  exact Prod.mk.inj h

theorem refinePartition_refines
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) :
    PartitionRefines p (refinePartition p) := by
  intro s1 s2 h
  exact (refinePartition_eq_implies p h).1

def iterateRefinement
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis} :
    Nat -> ObservablePartition fg -> ObservablePartition fg
  | 0, p => p
  | n + 1, p => iterateRefinement n (refinePartition p)

theorem iterateRefinement_refines
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (n : Nat)
    (p : ObservablePartition fg) :
    PartitionRefines p (iterateRefinement n p) := by
  induction n generalizing p with
  | zero =>
      exact partitionRefines_refl p
  | succ n ih =>
      exact partitionRefines_trans (refinePartition_refines p) (ih (refinePartition p))

def minimizationCandidate
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (fg : FiniteObservableGraph alpha vis) : ObservablePartition fg :=
  iterateRefinement fg.nodes.length (oneClassPartition fg)

def CoarsestStablePartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) : Prop :=
  StablePartition p /\
    forall q : ObservablePartition fg,
      StablePartition q -> PartitionRefines p q

end ObfuscationMath.Core.ObservableMinimization
