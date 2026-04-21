import ObfuscationMath.Core.TraceTransduction
import ObfuscationMath.Theorems.CompositionRecoverability

namespace ObfuscationMath.Theorems.TransductionComposition

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.TraceTransduction
open ObfuscationMath.Theorems.CompositionRecoverability

structure TransductionProtectionLayer (state srcVis dstVis : Type) where
  transducer : DeterministicTransducer state srcVis dstVis
  admissible : Trace srcVis -> Prop
  sourceAccepts : Trace srcVis -> Prop
  targetAccepts : Trace dstVis -> Prop
  sound :
    forall {trace : Trace srcVis},
      admissible trace ->
      sourceAccepts trace ->
      targetAccepts (run transducer trace)

def toTraceRecoveryStage
    {state srcVis dstVis : Type}
    (layer : TransductionProtectionLayer state srcVis dstVis) :
    TraceRecoveryStage srcVis dstVis where
  admissible := layer.admissible
  sourceAccepts := layer.sourceAccepts
  targetAccepts := layer.targetAccepts
  traceMap := run layer.transducer
  sound := layer.sound

def exactTransductionRecovery
    {state srcVis dstVis : Type}
    (layer : TransductionProtectionLayer state srcVis dstVis) : Prop :=
  exactTraceRecovery (toTraceRecoveryStage layer)

abbrev TransductionCompatibility
    {state1 state2 srcVis midVis dstVis : Type}
    (ab : TransductionProtectionLayer state1 srcVis midVis)
    (bc : TransductionProtectionLayer state2 midVis dstVis) :=
  StageCompatibility (toTraceRecoveryStage ab) (toTraceRecoveryStage bc)

def composeTransductionProtectionLayers
    {state1 state2 srcVis midVis dstVis : Type}
    (ab : TransductionProtectionLayer state1 srcVis midVis)
    (bc : TransductionProtectionLayer state2 midVis dstVis)
    (hcompat : TransductionCompatibility ab bc) :
    TransductionProtectionLayer (Prod state1 state2) srcVis dstVis where
  transducer := compose ab.transducer bc.transducer
  admissible := ab.admissible
  sourceAccepts := ab.sourceAccepts
  targetAccepts := bc.targetAccepts
  sound := by
    intro trace hadm hsrc
    have h :=
      (composeTraceRecoveryStages
        (toTraceRecoveryStage ab)
        (toTraceRecoveryStage bc)
        hcompat).sound
          (trace := trace)
          hadm
          hsrc
    simpa [toTraceRecoveryStage, run_compose] using h

def compatible_after_transduction_composition
    {state1 state2 state3 vis0 vis1 vis2 vis3 : Type}
    (s01 : TransductionProtectionLayer state1 vis0 vis1)
    (s12 : TransductionProtectionLayer state2 vis1 vis2)
    (s23 : TransductionProtectionLayer state3 vis2 vis3)
    (hcompat01 : TransductionCompatibility s01 s12)
    (hcompat12 : TransductionCompatibility s12 s23) :
    TransductionCompatibility
      (composeTransductionProtectionLayers s01 s12 hcompat01)
      s23 where
  admissible := by
    intro trace hadm
    have h : s23.admissible (run s12.transducer (run s01.transducer trace)) :=
      hcompat12.admissible (hcompat01.admissible hadm)
    change s23.admissible (run (compose s01.transducer s12.transducer) trace)
    simpa [run_compose] using h
  acceptance := by
    intro trace hadm
    have h :
        s12.targetAccepts (run s12.transducer (run s01.transducer trace)) <->
          s23.sourceAccepts (run s12.transducer (run s01.transducer trace)) :=
      hcompat12.acceptance (hcompat01.admissible hadm)
    change
      s12.targetAccepts (run (compose s01.transducer s12.transducer) trace) <->
        s23.sourceAccepts (run (compose s01.transducer s12.transducer) trace)
    simpa [run_compose] using h

theorem compose_exact_transduction_layers
    {state1 state2 srcVis midVis dstVis : Type}
    (ab : TransductionProtectionLayer state1 srcVis midVis)
    (bc : TransductionProtectionLayer state2 midVis dstVis)
    (hcompat : TransductionCompatibility ab bc)
    (hab : exactTransductionRecovery ab)
    (hbc : exactTransductionRecovery bc) :
    exactTransductionRecovery
      (composeTransductionProtectionLayers ab bc hcompat) := by
  intro trace hadm
  constructor
  · intro hsrc
    exact (composeTransductionProtectionLayers ab bc hcompat).sound hadm hsrc
  · intro hdst
    have hdst' : bc.targetAccepts (run bc.transducer (run ab.transducer trace)) := by
      change bc.targetAccepts (run (compose ab.transducer bc.transducer) trace) at hdst
      simpa [run_compose] using hdst
    have hmidSource : bc.sourceAccepts (run ab.transducer trace) :=
      (hbc (hcompat.admissible hadm)).2 hdst'
    have habTarget : ab.targetAccepts (run ab.transducer trace) :=
      (hcompat.acceptance hadm).2 hmidSource
    exact (hab hadm).2 habTarget

theorem three_stage_exact_transduction_recovery
    {state0 state1 state2 vis0 vis1 vis2 vis3 : Type}
    (s01 : TransductionProtectionLayer state0 vis0 vis1)
    (s12 : TransductionProtectionLayer state1 vis1 vis2)
    (s23 : TransductionProtectionLayer state2 vis2 vis3)
    (hcompat01 : TransductionCompatibility s01 s12)
    (hcompat12 : TransductionCompatibility s12 s23)
    (hexact01 : exactTransductionRecovery s01)
    (hexact12 : exactTransductionRecovery s12)
    (hexact23 : exactTransductionRecovery s23) :
    exactTransductionRecovery
      (composeTransductionProtectionLayers
        (composeTransductionProtectionLayers s01 s12 hcompat01)
        s23
        (compatible_after_transduction_composition
          s01 s12 s23 hcompat01 hcompat12)) := by
  apply compose_exact_transduction_layers
  · exact compose_exact_transduction_layers s01 s12 hcompat01 hexact01 hexact12
  · exact hexact23

end ObfuscationMath.Theorems.TransductionComposition
