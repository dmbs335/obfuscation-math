import ObfuscationMath.Theorems.ObservableResidualTraceQuotient
import ObfuscationMath.Theorems.ObservableMinimizationCorrectness
import ObfuscationMath.Theorems.ObservableQuotientIsomorphism

namespace ObfuscationMath.Theorems.ObservableResidualDerivative

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Theorems.ObservableBisimulationTrace
open ObfuscationMath.Theorems.ObservableTraceQuotient
open ObfuscationMath.Theorems.ObservableMinimizationCorrectness
open ObfuscationMath.Theorems.ObservableQuotientIsomorphism
open ObfuscationMath.Theorems.ObservableResidualTraceQuotient

def residualDerivative
    {vis : Type}
    (lang : Trace vis -> Prop)
    (act : vis) : Trace vis -> Prop :=
  fun trace => lang (act :: trace)

noncomputable def classResidualTraceLanguage
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (cls : RealizedClass p) : Trace vis -> Prop :=
  residualTraceLanguage fg.graph (realizedClassWitness cls)

theorem classResidualTraceLanguage_exact
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (hstable : StablePartition p)
    [DecidableEq p.Class]
    (cls : RealizedClass p)
    {s : alpha}
    (hs : p.classOf s = cls.1) :
    classResidualTraceLanguage cls = residualTraceLanguage fg.graph s := by
  funext trace
  apply propext
  have hclass : p.classOf (realizedClassWitness cls) = p.classOf s := by
    calc
      p.classOf (realizedClassWitness cls) = cls.1 := realizedClassWitness_exact cls
      _ = p.classOf s := hs.symm
  exact stable_partition_sameClass_implies_traceEquivalent p hstable hclass trace

def classResidualDerivativeCover
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (hstable : StablePartition p)
    [DecidableEq p.Class]
    (src : RealizedClass p)
    (act : vis) : Trace vis -> Prop :=
  fun trace =>
    Exists fun dst : RealizedClass p =>
      observableGraphHasEdge (stablePartitionGraph p hstable) src.1 act dst.1 /\
        classResidualTraceLanguage dst trace

theorem class_residual_derivative_exact
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (hstable : StablePartition p)
    [DecidableEq p.Class]
    (src : RealizedClass p)
    (act : vis) :
    residualDerivative (classResidualTraceLanguage src) act =
      classResidualDerivativeCover hstable src act := by
  funext trace
  apply propext
  constructor
  · intro htrace
    rcases htrace with ⟨dstFinal, mid, hedge, htraceRest⟩
    let dstCls : RealizedClass p := ⟨p.classOf mid, partitionClass_mem p mid⟩
    have hedgeQ :
        observableGraphHasEdge (stablePartitionGraph p hstable) src.1 act dstCls.1 := by
      have hsem :
          semanticQuotientEdge (stablePartitionQuotient p hstable) src.1 act dstCls.1 := by
        exact ⟨realizedClassWitness src, mid, realizedClassWitness_exact src, hedge, rfl⟩
      exact (quotient_graph_exact (stablePartitionQuotient p hstable) src.1 act dstCls.1).2 hsem
    have hrest : residualTraceLanguage fg.graph mid trace := by
      exact ⟨dstFinal, htraceRest⟩
    have hEq :
        classResidualTraceLanguage dstCls = residualTraceLanguage fg.graph mid :=
      classResidualTraceLanguage_exact hstable dstCls rfl
    have hlang : classResidualTraceLanguage dstCls trace := by
      rw [hEq]
      exact hrest
    exact ⟨dstCls, hedgeQ, hlang⟩
  · intro hcover
    rcases hcover with ⟨dst, hedgeQ, hlang⟩
    have hsem :
        semanticQuotientEdge (stablePartitionQuotient p hstable) src.1 act dst.1 := by
      exact (quotient_graph_exact (stablePartitionQuotient p hstable) src.1 act dst.1).1 hedgeQ
    rcases hsem with ⟨s, t, hs, hedge, ht⟩
    have hsLang :
        classResidualTraceLanguage src = residualTraceLanguage fg.graph s :=
      classResidualTraceLanguage_exact hstable src hs
    have htLang :
        classResidualTraceLanguage dst = residualTraceLanguage fg.graph t :=
      classResidualTraceLanguage_exact hstable dst ht
    have hrest : residualTraceLanguage fg.graph t trace := by
      rw [← htLang]
      exact hlang
    have hcons : residualTraceLanguage fg.graph s (act :: trace) := by
      rcases hrest with ⟨dstFinal, htraceRest⟩
      exact ⟨dstFinal, t, hedge, htraceRest⟩
    have hsrc : classResidualTraceLanguage src (act :: trace) := by
      rw [hsLang]
      exact hcons
    simpa [residualDerivative] using hsrc

end ObfuscationMath.Theorems.ObservableResidualDerivative
