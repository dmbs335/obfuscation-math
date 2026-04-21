import ObfuscationMath.Theorems.ObservableResidualMachine
import ObfuscationMath.Theorems.ObservableQuotientFactor

namespace ObfuscationMath.Theorems.ObservableResidualMachineUniversal

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableMinimizationCorrectness
open ObfuscationMath.Theorems.ObservableTraceQuotient
open ObfuscationMath.Theorems.ObservableQuotientFactor
open ObfuscationMath.Theorems.ObservableQuotientIsomorphism
open ObfuscationMath.Theorems.ObservableResidualDerivative
open ObfuscationMath.Theorems.ObservableResidualTraceQuotient
open ObfuscationMath.Theorems.ObservableResidualMachine

structure ResidualTraceMachineHomomorphism
    {vis : Type}
    (m1 m2 : ResidualTraceMachine vis) where
  toFun : m1.State -> m2.State
  surjective : forall dst : m2.State, Exists fun src => toFun src = dst
  step_preserving :
    forall (src : m1.State) (act : vis) (dst : m1.State),
      m1.step src act dst ->
        m2.step (toFun src) act (toFun dst)
  language_eq :
    forall src : m1.State, m1.language src = m2.language (toFun src)

noncomputable def refinementInducesResidualTraceMachineHomomorphism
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
    ResidualTraceMachineHomomorphism
      (residualTraceMachineOfStablePartition hq)
      (residualTraceMachineOfStablePartition hp) where
  toFun := realizedClassCollapse hrefine
  surjective := realizedClassCollapse_surjective hrefine
  step_preserving := by
    intro src act dst hedge
    exact
      (refinement_stable_partitions_factor hp hq hrefine).edge_preserving
        src act dst hedge
  language_eq := by
    intro cls
    change
      classResidualTraceLanguage cls =
        classResidualTraceLanguage (realizedClassCollapse hrefine cls)
    let s := realizedClassWitness cls
    have hs : q.classOf s = cls.1 := realizedClassWitness_exact cls
    have hpClass : (realizedClassCollapse hrefine cls).1 = p.classOf s :=
      realizedClassCollapse_exact hrefine cls hs
    calc
      classResidualTraceLanguage cls = residualTraceLanguage fg.graph s :=
        classResidualTraceLanguage_exact hq cls hs
      _ = classResidualTraceLanguage (realizedClassCollapse hrefine cls) := by
        symm
        exact classResidualTraceLanguage_exact hp (realizedClassCollapse hrefine cls) hpClass

structure TerminalResidualTraceMachine
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (m : ResidualTraceMachine vis) where
  factor :
    forall {q : ObservablePartition fg} (hq : StablePartition q),
      Nonempty (ResidualTraceMachineHomomorphism
        (@residualTraceMachineOfStablePartition alpha vis _ _ fg q hq
          (Classical.typeDecidableEq q.Class))
        m)

noncomputable def coarsestStablePartitionInducesTerminalResidualMachine
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    [DecidableEq p.Class]
    (hp : CoarsestStablePartition p) :
    let m : ResidualTraceMachine vis :=
      @residualTraceMachineOfStablePartition alpha vis _ _ fg p hp.1 inferInstance
    TerminalResidualTraceMachine (fg := fg) m := by
  refine { factor := ?_ }
  intro q hq
  let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
  exact Nonempty.intro
    (refinementInducesResidualTraceMachineHomomorphism hp.1 hq (hp.2 q hq))

noncomputable def canonicalResidualTraceMachineFactor
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : ResidualTraceQuotientUniversalWitness fg)
    {q : ObservablePartition fg}
    (hq : StablePartition q) :
    ResidualTraceMachineHomomorphism
      (@residualTraceMachineOfStablePartition alpha vis _ _ fg q hq
        (Classical.typeDecidableEq q.Class))
      (canonicalResidualTraceMachine w) := by
  let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
  let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
  have hwResidual :
      ResidualTraceQuotientPartition w.partition :=
    partitionOfResidualTraceQuotientUniversalWitness w
  have hwTrace : TraceQuotientPartition w.partition :=
    (residualTraceQuotientPartition_iff_traceQuotientPartition w.partition).1 hwResidual
  exact
    refinementInducesResidualTraceMachineHomomorphism
      w.terminal.stable
      hq
      ((trace_quotient_partition_is_coarsest w.partition hwTrace).2 q hq)

noncomputable def canonicalResidualTraceMachine_is_terminal
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : ResidualTraceQuotientUniversalWitness fg) :
    let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
    let m : ResidualTraceMachine vis :=
      @residualTraceMachineOfStablePartition alpha vis _ _ fg
        w.partition w.terminal.stable inferInstance
    TerminalResidualTraceMachine (fg := fg) m := by
  let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
  refine { factor := ?_ }
  intro q hq
  let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
  simpa [canonicalResidualTraceMachine] using
    (Nonempty.intro (canonicalResidualTraceMachineFactor w hq) :
      Nonempty (ResidualTraceMachineHomomorphism
        (@residualTraceMachineOfStablePartition alpha vis _ _ fg q hq
          (Classical.typeDecidableEq q.Class))
        (canonicalResidualTraceMachine w)))

end ObfuscationMath.Theorems.ObservableResidualMachineUniversal
