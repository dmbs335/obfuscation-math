import ObfuscationMath.Core.ObservableTrace

namespace ObfuscationMath.Theorems.CompositionRecoverability

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace

structure TraceRecoveryStage (srcVis dstVis : Type) where
  admissible : Trace srcVis -> Prop
  sourceAccepts : Trace srcVis -> Prop
  targetAccepts : Trace dstVis -> Prop
  traceMap : Trace srcVis -> Trace dstVis
  sound :
    ∀ {trace : Trace srcVis},
      admissible trace ->
      sourceAccepts trace ->
      targetAccepts (traceMap trace)

def exactTraceRecovery {srcVis dstVis : Type}
    (stage : TraceRecoveryStage srcVis dstVis) : Prop :=
  ∀ {trace : Trace srcVis},
    stage.admissible trace ->
    (stage.sourceAccepts trace ↔ stage.targetAccepts (stage.traceMap trace))

structure StageCompatibility {srcVis midVis dstVis : Type}
    (ab : TraceRecoveryStage srcVis midVis)
    (bc : TraceRecoveryStage midVis dstVis) where
  admissible :
    ∀ {trace : Trace srcVis},
      ab.admissible trace ->
      bc.admissible (ab.traceMap trace)
  acceptance :
    ∀ {trace : Trace srcVis},
      ab.admissible trace ->
      (ab.targetAccepts (ab.traceMap trace) ↔
        bc.sourceAccepts (ab.traceMap trace))

def composeTraceRecoveryStages
    {srcVis midVis dstVis : Type}
    (ab : TraceRecoveryStage srcVis midVis)
    (bc : TraceRecoveryStage midVis dstVis)
    (hcompat : StageCompatibility ab bc) :
    TraceRecoveryStage srcVis dstVis where
  admissible := ab.admissible
  sourceAccepts := ab.sourceAccepts
  targetAccepts := bc.targetAccepts
  traceMap := fun trace => bc.traceMap (ab.traceMap trace)
  sound := by
    intro trace hadm hsrc
    have hmid : ab.targetAccepts (ab.traceMap trace) :=
      ab.sound hadm hsrc
    exact bc.sound (hcompat.admissible hadm) ((hcompat.acceptance hadm).1 hmid)

theorem compose_trace_recovery_stages
    {srcVis midVis dstVis : Type}
    (ab : TraceRecoveryStage srcVis midVis)
    (bc : TraceRecoveryStage midVis dstVis)
    (hcompat : StageCompatibility ab bc)
    {trace : Trace srcVis} :
    ab.admissible trace ->
    ab.sourceAccepts trace ->
    bc.targetAccepts (bc.traceMap (ab.traceMap trace)) := by
  intro hadm hsrc
  exact (composeTraceRecoveryStages ab bc hcompat).sound hadm hsrc

def compatible_after_composition
    {srcVis midVis dstVis finVis : Type}
    (ab : TraceRecoveryStage srcVis midVis)
    (bc : TraceRecoveryStage midVis dstVis)
    (cd : TraceRecoveryStage dstVis finVis)
    (hcompatAB : StageCompatibility ab bc)
    (hcompatBC : StageCompatibility bc cd) :
    StageCompatibility (composeTraceRecoveryStages ab bc hcompatAB) cd where
  admissible := by
    intro trace hadm
    exact hcompatBC.admissible (hcompatAB.admissible hadm)
  acceptance := by
    intro trace hadm
    exact hcompatBC.acceptance (hcompatAB.admissible hadm)

theorem compose_exact_trace_recovery_stages
    {srcVis midVis dstVis : Type}
    (ab : TraceRecoveryStage srcVis midVis)
    (bc : TraceRecoveryStage midVis dstVis)
    (hcompat : StageCompatibility ab bc)
    (hab : exactTraceRecovery ab)
    (hbc : exactTraceRecovery bc) :
    exactTraceRecovery (composeTraceRecoveryStages ab bc hcompat) := by
  intro trace hadm
  constructor
  · intro hsrc
    have hmid : ab.targetAccepts (ab.traceMap trace) :=
      (hab hadm).1 hsrc
    exact (hbc (hcompat.admissible hadm)).1 ((hcompat.acceptance hadm).1 hmid)
  · intro hdst
    have hmid : bc.sourceAccepts (ab.traceMap trace) :=
      (hbc (hcompat.admissible hadm)).2 hdst
    exact (hab hadm).2 ((hcompat.acceptance hadm).2 hmid)

theorem three_stage_exact_trace_recovery
    {vis0 vis1 vis2 vis3 : Type}
    (s01 : TraceRecoveryStage vis0 vis1)
    (s12 : TraceRecoveryStage vis1 vis2)
    (s23 : TraceRecoveryStage vis2 vis3)
    (hcompat01 : StageCompatibility s01 s12)
    (hcompat12 : StageCompatibility s12 s23)
    (hexact01 : exactTraceRecovery s01)
    (hexact12 : exactTraceRecovery s12)
    (hexact23 : exactTraceRecovery s23) :
    exactTraceRecovery
      (composeTraceRecoveryStages
        (composeTraceRecoveryStages s01 s12 hcompat01)
        s23
        (compatible_after_composition s01 s12 s23 hcompat01 hcompat12)) := by
  apply compose_exact_trace_recovery_stages
  · exact compose_exact_trace_recovery_stages s01 s12 hcompat01 hexact01 hexact12
  · exact hexact23

def graphAcceptsFrom
    {state vis : Type}
    [DecidableEq state]
    [DecidableEq vis]
    (g : ObservableGraph state vis)
    (entry : state) : Trace vis -> Prop :=
  fun trace => graphAcceptsTrace g entry trace

def graphTraceRecoveryStage
    {srcState srcVis dstState dstVis : Type}
    [DecidableEq srcState]
    [DecidableEq srcVis]
    [DecidableEq dstState]
    [DecidableEq dstVis]
    (sourceGraph : ObservableGraph srcState srcVis)
    (sourceEntry : srcState)
    (targetGraph : ObservableGraph dstState dstVis)
    (targetEntry : dstState)
    (admissible : Trace srcVis -> Prop)
    (traceMap : Trace srcVis -> Trace dstVis)
    (hsound :
      ∀ {trace : Trace srcVis},
        admissible trace ->
        graphAcceptsTrace sourceGraph sourceEntry trace ->
        graphAcceptsTrace targetGraph targetEntry (traceMap trace)) :
    TraceRecoveryStage srcVis dstVis where
  admissible := admissible
  sourceAccepts := graphAcceptsFrom sourceGraph sourceEntry
  targetAccepts := graphAcceptsFrom targetGraph targetEntry
  traceMap := traceMap
  sound := hsound

end ObfuscationMath.Theorems.CompositionRecoverability
