import ObfuscationMath.Theorems.ObservableResidualDerivative
import ObfuscationMath.Theorems.ObservableTraceQuotientWitness

namespace ObfuscationMath.Theorems.ObservableResidualMachine

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableMinimizationCorrectness
open ObfuscationMath.Theorems.ObservableQuotientIsomorphism
open ObfuscationMath.Theorems.ObservableTraceQuotient
open ObfuscationMath.Theorems.ObservableTraceQuotientWitness
open ObfuscationMath.Theorems.ObservableResidualTraceQuotient
open ObfuscationMath.Theorems.ObservableResidualDerivative

structure ResidualTraceMachine (vis : Type) where
  State : Type
  language : State -> Trace vis -> Prop
  step : State -> vis -> State -> Prop
  derivative_exact :
    forall (src : State) (act : vis),
      residualDerivative (language src) act =
        fun trace => Exists fun dst : State =>
          step src act dst /\ language dst trace

noncomputable def residualTraceMachineOfStablePartition
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (hstable : StablePartition p)
    [DecidableEq p.Class] :
    ResidualTraceMachine vis where
  State := RealizedClass p
  language := classResidualTraceLanguage
  step := fun src act dst =>
    observableGraphHasEdge (stablePartitionGraph p hstable) src.1 act dst.1
  derivative_exact := by
    intro src act
    exact class_residual_derivative_exact hstable src act

noncomputable def canonicalResidualTraceMachine
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : ResidualTraceQuotientUniversalWitness fg) :
    let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
    ResidualTraceMachine vis := by
  let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
  exact residualTraceMachineOfStablePartition w.terminal.stable

theorem canonicalResidualTraceMachine_step_eq
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : ResidualTraceQuotientUniversalWitness fg) :
    let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
    (canonicalResidualTraceMachine w).step =
      (fun src act dst =>
        observableGraphHasEdge (stablePartitionGraph w.partition w.terminal.stable)
          src.1 act dst.1) := by
  let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
  rfl

theorem canonicalResidualTraceMachine_language_eq
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : ResidualTraceQuotientUniversalWitness fg) :
    let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
    (canonicalResidualTraceMachine w).language = classResidualTraceLanguage := by
  let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
  rfl

structure ResidualTraceMachineIsomorphism
    {vis : Type}
    (m1 m2 : ResidualTraceMachine vis) where
  toFun : m1.State -> m2.State
  invFun : m2.State -> m1.State
  left_inv : forall s, invFun (toFun s) = s
  right_inv : forall s, toFun (invFun s) = s
  step_iff :
    forall (src : m1.State) (act : vis) (dst : m1.State),
      m1.step src act dst <-> m2.step (toFun src) act (toFun dst)
  language_eq :
    forall s, m1.language s = m2.language (toFun s)

noncomputable def sameRelationStablePartitionsInduceIsomorphicResidualMachines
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
    ResidualTraceMachineIsomorphism
      (residualTraceMachineOfStablePartition hp)
      (residualTraceMachineOfStablePartition hq) where
  toFun := realizedClassTransfer hrel
  invFun := realizedClassTransfer (samePartitionRelation_symm hrel)
  left_inv := realizedClassTransfer_left_inv hrel
  right_inv := realizedClassTransfer_right_inv hrel
  step_iff := by
    intro src act dst
    exact (same_relation_stable_partitions_are_isomorphic hp hq hrel).edge_iff src act dst
  language_eq := by
    intro cls
    let s := realizedClassWitness cls
    have hs : p.classOf s = cls.1 := realizedClassWitness_exact cls
    have hqClass : (realizedClassTransfer hrel cls).1 = q.classOf s := by
      exact realizedClassTransfer_exact hrel cls hs
    calc
      classResidualTraceLanguage cls = residualTraceLanguage fg.graph s :=
        classResidualTraceLanguage_exact hp cls hs
      _ = classResidualTraceLanguage (realizedClassTransfer hrel cls) := by
        symm
        exact classResidualTraceLanguage_exact hq (realizedClassTransfer hrel cls) hqClass

noncomputable def residualWitnessesInduceIsomorphicResidualMachines
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w1 w2 : ResidualTraceQuotientUniversalWitness fg) :
    let _ : DecidableEq w1.partition.Class := Classical.typeDecidableEq w1.partition.Class
    let _ : DecidableEq w2.partition.Class := Classical.typeDecidableEq w2.partition.Class
    ResidualTraceMachineIsomorphism
      (canonicalResidualTraceMachine w1)
      (canonicalResidualTraceMachine w2) := by
  let _ : DecidableEq w1.partition.Class := Classical.typeDecidableEq w1.partition.Class
  let _ : DecidableEq w2.partition.Class := Classical.typeDecidableEq w2.partition.Class
  exact sameRelationStablePartitionsInduceIsomorphicResidualMachines
    w1.terminal.stable
    w2.terminal.stable
    (residualTraceQuotientUniversalWitness_sameRelation w1 w2)

end ObfuscationMath.Theorems.ObservableResidualMachine
