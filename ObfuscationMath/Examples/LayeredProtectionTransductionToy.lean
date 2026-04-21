import ObfuscationMath.Core.TraceTransduction
import ObfuscationMath.Theorems.TransductionComposition
import ObfuscationMath.Examples.LayeredProtectionCompositionToy

namespace ObfuscationMath.Examples.LayeredProtectionTransductionToy

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.TraceTransduction
open ObfuscationMath.Theorems.TransductionComposition
open ObfuscationMath.Examples.LayeredProtectionCompositionToy

def packingEraseTransducer :
    DeterministicTransducer PUnit ProtectedVisible FlattenedVisible where
  init := PUnit.unit
  step := fun _ act =>
    match act with
    | ProtectedVisible.writePayload => (PUnit.unit, [])
    | ProtectedVisible.resolveImports => (PUnit.unit, [])
    | ProtectedVisible.loadHandler => (PUnit.unit, [FlattenedVisible.loadHandler])
    | ProtectedVisible.dispatch => (PUnit.unit, [FlattenedVisible.dispatch])
    | ProtectedVisible.pushLit => (PUnit.unit, [FlattenedVisible.pushLit])
    | ProtectedVisible.jumpZero => (PUnit.unit, [FlattenedVisible.jumpZero])
    | ProtectedVisible.add => (PUnit.unit, [FlattenedVisible.add])

def flatteningEraseTransducer :
    DeterministicTransducer PUnit FlattenedVisible SemanticVisible where
  init := PUnit.unit
  step := fun _ act =>
    match act with
    | FlattenedVisible.loadHandler => (PUnit.unit, [])
    | FlattenedVisible.dispatch => (PUnit.unit, [])
    | FlattenedVisible.pushLit => (PUnit.unit, [SemanticVisible.pushLit])
    | FlattenedVisible.jumpZero => (PUnit.unit, [SemanticVisible.jumpZero])
    | FlattenedVisible.add => (PUnit.unit, [SemanticVisible.add])

inductive SummaryState where
  | start
  | sawPush
deriving DecidableEq, Repr

def virtualizationSummaryTransducer :
    DeterministicTransducer SummaryState SemanticVisible CanonicalVisible where
  init := SummaryState.start
  step := fun st act =>
    match st, act with
    | SummaryState.start, SemanticVisible.pushLit => (SummaryState.sawPush, [])
    | SummaryState.start, SemanticVisible.jumpZero => (SummaryState.start, [])
    | SummaryState.start, SemanticVisible.add => (SummaryState.start, [])
    | SummaryState.sawPush, SemanticVisible.pushLit => (SummaryState.sawPush, [])
    | SummaryState.sawPush, SemanticVisible.jumpZero =>
        (SummaryState.start, canonicalZeroTrace)
    | SummaryState.sawPush, SemanticVisible.add =>
        (SummaryState.start, canonicalNonzeroTrace)

theorem packingEraseTransducer_jump :
    run packingEraseTransducer packedJumpTrace = flattenedJumpTrace := by
  rfl

theorem packingEraseTransducer_add :
    run packingEraseTransducer packedAddTrace = flattenedAddTrace := by
  rfl

theorem flatteningEraseTransducer_jump :
    run flatteningEraseTransducer flattenedJumpTrace = semanticJumpTrace := by
  rfl

theorem flatteningEraseTransducer_add :
    run flatteningEraseTransducer flattenedAddTrace = semanticAddTrace := by
  rfl

theorem virtualizationSummaryTransducer_jump :
    run virtualizationSummaryTransducer semanticJumpTrace = canonicalZeroTrace := by
  rfl

theorem virtualizationSummaryTransducer_add :
    run virtualizationSummaryTransducer semanticAddTrace = canonicalNonzeroTrace := by
  rfl

def packingTransductionLayer :
    TransductionProtectionLayer PUnit ProtectedVisible FlattenedVisible where
  transducer := packingEraseTransducer
  admissible := packedAdmissible
  sourceAccepts := packedAccepts
  targetAccepts := flattenedAccepts
  sound := by
    intro trace hadm _
    cases hadm with
    | inl hjump =>
        left
        simpa [packedAccepts, packedAdmissible, hjump] using packingEraseTransducer_jump
    | inr hadd =>
        right
        simpa [packedAccepts, packedAdmissible, hadd] using packingEraseTransducer_add

def flatteningTransductionLayer :
    TransductionProtectionLayer PUnit FlattenedVisible SemanticVisible where
  transducer := flatteningEraseTransducer
  admissible := flattenedAdmissible
  sourceAccepts := flattenedAccepts
  targetAccepts := semanticAccepts
  sound := by
    intro trace hadm _
    cases hadm with
    | inl hjump =>
        left
        simpa [flattenedAccepts, flattenedAdmissible, hjump] using
          flatteningEraseTransducer_jump
    | inr hadd =>
        right
        simpa [flattenedAccepts, flattenedAdmissible, hadd] using
          flatteningEraseTransducer_add

def virtualizationTransductionLayer :
    TransductionProtectionLayer SummaryState SemanticVisible CanonicalVisible where
  transducer := virtualizationSummaryTransducer
  admissible := semanticAdmissible
  sourceAccepts := semanticAccepts
  targetAccepts := canonicalAccepts
  sound := by
    intro trace hadm _
    cases hadm with
    | inl hjump =>
        left
        simpa [semanticAccepts, semanticAdmissible, hjump] using
          virtualizationSummaryTransducer_jump
    | inr hadd =>
        right
        simpa [semanticAccepts, semanticAdmissible, hadd] using
          virtualizationSummaryTransducer_add

def packingFlatteningTransductionCompatibility :
    TransductionCompatibility packingTransductionLayer flatteningTransductionLayer where
  admissible := by
    intro trace hadm
    cases hadm with
    | inl hjump =>
        left
        simpa [hjump] using packingEraseTransducer_jump
    | inr hadd =>
        right
        simpa [hadd] using packingEraseTransducer_add
  acceptance := by
    intro trace _
    constructor <;> intro h
    · exact h
    · exact h

def flatteningVirtualizationTransductionCompatibility :
    TransductionCompatibility flatteningTransductionLayer virtualizationTransductionLayer where
  admissible := by
    intro trace hadm
    cases hadm with
    | inl hjump =>
        left
        simpa [hjump] using flatteningEraseTransducer_jump
    | inr hadd =>
        right
        simpa [hadd] using flatteningEraseTransducer_add
  acceptance := by
    intro trace _
    constructor <;> intro h
    · exact h
    · exact h

theorem packingTransductionLayer_exact :
    exactTransductionRecovery packingTransductionLayer := by
  intro trace hadm
  constructor
  · intro h
    exact packingTransductionLayer.sound hadm h
  · intro _
    exact hadm

theorem flatteningTransductionLayer_exact :
    exactTransductionRecovery flatteningTransductionLayer := by
  intro trace hadm
  constructor
  · intro h
    exact flatteningTransductionLayer.sound hadm h
  · intro _
    exact hadm

theorem virtualizationTransductionLayer_exact :
    exactTransductionRecovery virtualizationTransductionLayer := by
  intro trace hadm
  constructor
  · intro h
    exact virtualizationTransductionLayer.sound hadm h
  · intro _
    exact hadm

def protectedPipelineTransductionLayer :=
  composeTransductionProtectionLayers
    (composeTransductionProtectionLayers
      packingTransductionLayer
      flatteningTransductionLayer
      packingFlatteningTransductionCompatibility)
    virtualizationTransductionLayer
    (compatible_after_transduction_composition
      packingTransductionLayer
      flatteningTransductionLayer
      virtualizationTransductionLayer
      packingFlatteningTransductionCompatibility
      flatteningVirtualizationTransductionCompatibility)

theorem protectedPipelineTransduction_exact :
    exactTransductionRecovery protectedPipelineTransductionLayer := by
  exact three_stage_exact_transduction_recovery
    packingTransductionLayer
    flatteningTransductionLayer
    virtualizationTransductionLayer
    packingFlatteningTransductionCompatibility
    flatteningVirtualizationTransductionCompatibility
    packingTransductionLayer_exact
    flatteningTransductionLayer_exact
    virtualizationTransductionLayer_exact

example :
    run packingEraseTransducer packedJumpTrace = erasePackingTrace packedJumpTrace := by
  simp [packingEraseTransducer_jump, erasePackingTrace_jump]

example :
    protectedPipelineTransductionLayer.sourceAccepts packedJumpTrace ->
      protectedPipelineTransductionLayer.targetAccepts
        (run protectedPipelineTransductionLayer.transducer packedJumpTrace) := by
  intro hsrc
  have h :
      protectedPipelineTransductionLayer.sourceAccepts packedJumpTrace <->
        protectedPipelineTransductionLayer.targetAccepts
          (run protectedPipelineTransductionLayer.transducer packedJumpTrace) :=
    protectedPipelineTransduction_exact (trace := packedJumpTrace) (Or.inl rfl)
  exact h.1 hsrc

example :
    protectedPipelineTransductionLayer.sourceAccepts packedAddTrace ->
      protectedPipelineTransductionLayer.targetAccepts
        (run protectedPipelineTransductionLayer.transducer packedAddTrace) := by
  intro hsrc
  have h :
      protectedPipelineTransductionLayer.sourceAccepts packedAddTrace <->
        protectedPipelineTransductionLayer.targetAccepts
          (run protectedPipelineTransductionLayer.transducer packedAddTrace) :=
    protectedPipelineTransduction_exact (trace := packedAddTrace) (Or.inr rfl)
  exact h.1 hsrc

end ObfuscationMath.Examples.LayeredProtectionTransductionToy
