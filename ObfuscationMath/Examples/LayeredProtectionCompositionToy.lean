import ObfuscationMath.Theorems.CompositionRecoverability

namespace ObfuscationMath.Examples.LayeredProtectionCompositionToy

open ObfuscationMath.Core.Trace
open ObfuscationMath.Theorems.CompositionRecoverability

inductive ProtectedVisible where
  | writePayload
  | resolveImports
  | loadHandler
  | dispatch
  | pushLit
  | jumpZero
  | add
deriving DecidableEq, Repr

inductive FlattenedVisible where
  | loadHandler
  | dispatch
  | pushLit
  | jumpZero
  | add
deriving DecidableEq, Repr

inductive SemanticVisible where
  | pushLit
  | jumpZero
  | add
deriving DecidableEq, Repr

inductive CanonicalVisible where
  | zeroBranch
  | nonzeroBranch
deriving DecidableEq, Repr

def packedJumpTrace : Trace ProtectedVisible :=
  [ ProtectedVisible.writePayload
  , ProtectedVisible.resolveImports
  , ProtectedVisible.loadHandler
  , ProtectedVisible.pushLit
  , ProtectedVisible.dispatch
  , ProtectedVisible.jumpZero
  ]

def packedAddTrace : Trace ProtectedVisible :=
  [ ProtectedVisible.writePayload
  , ProtectedVisible.resolveImports
  , ProtectedVisible.loadHandler
  , ProtectedVisible.pushLit
  , ProtectedVisible.dispatch
  , ProtectedVisible.add
  ]

def flattenedJumpTrace : Trace FlattenedVisible :=
  [ FlattenedVisible.loadHandler
  , FlattenedVisible.pushLit
  , FlattenedVisible.dispatch
  , FlattenedVisible.jumpZero
  ]

def flattenedAddTrace : Trace FlattenedVisible :=
  [ FlattenedVisible.loadHandler
  , FlattenedVisible.pushLit
  , FlattenedVisible.dispatch
  , FlattenedVisible.add
  ]

def semanticJumpTrace : Trace SemanticVisible :=
  [SemanticVisible.pushLit, SemanticVisible.jumpZero]

def semanticAddTrace : Trace SemanticVisible :=
  [SemanticVisible.pushLit, SemanticVisible.add]

def canonicalZeroTrace : Trace CanonicalVisible :=
  [CanonicalVisible.zeroBranch]

def canonicalNonzeroTrace : Trace CanonicalVisible :=
  [CanonicalVisible.nonzeroBranch]

def erasePackingTrace : Trace ProtectedVisible -> Trace FlattenedVisible
  | [] => []
  | ProtectedVisible.writePayload :: rest => erasePackingTrace rest
  | ProtectedVisible.resolveImports :: rest => erasePackingTrace rest
  | ProtectedVisible.loadHandler :: rest => FlattenedVisible.loadHandler :: erasePackingTrace rest
  | ProtectedVisible.dispatch :: rest => FlattenedVisible.dispatch :: erasePackingTrace rest
  | ProtectedVisible.pushLit :: rest => FlattenedVisible.pushLit :: erasePackingTrace rest
  | ProtectedVisible.jumpZero :: rest => FlattenedVisible.jumpZero :: erasePackingTrace rest
  | ProtectedVisible.add :: rest => FlattenedVisible.add :: erasePackingTrace rest

def eraseDispatcherTrace : Trace FlattenedVisible -> Trace SemanticVisible
  | [] => []
  | FlattenedVisible.loadHandler :: rest => eraseDispatcherTrace rest
  | FlattenedVisible.dispatch :: rest => eraseDispatcherTrace rest
  | FlattenedVisible.pushLit :: rest => SemanticVisible.pushLit :: eraseDispatcherTrace rest
  | FlattenedVisible.jumpZero :: rest => SemanticVisible.jumpZero :: eraseDispatcherTrace rest
  | FlattenedVisible.add :: rest => SemanticVisible.add :: eraseDispatcherTrace rest

def summarizeVirtualTrace : Trace SemanticVisible -> Trace CanonicalVisible
  | [SemanticVisible.pushLit, SemanticVisible.jumpZero] => canonicalZeroTrace
  | [SemanticVisible.pushLit, SemanticVisible.add] => canonicalNonzeroTrace
  | _ => []

def packedAdmissible (trace : Trace ProtectedVisible) : Prop :=
  trace = packedJumpTrace ∨ trace = packedAddTrace

def flattenedAdmissible (trace : Trace FlattenedVisible) : Prop :=
  trace = flattenedJumpTrace ∨ trace = flattenedAddTrace

def semanticAdmissible (trace : Trace SemanticVisible) : Prop :=
  trace = semanticJumpTrace ∨ trace = semanticAddTrace

def packedAccepts : Trace ProtectedVisible -> Prop := packedAdmissible
def flattenedAccepts : Trace FlattenedVisible -> Prop := flattenedAdmissible
def semanticAccepts : Trace SemanticVisible -> Prop := semanticAdmissible

def canonicalAccepts : Trace CanonicalVisible -> Prop :=
  fun trace => trace = canonicalZeroTrace ∨ trace = canonicalNonzeroTrace

theorem erasePackingTrace_jump :
    erasePackingTrace packedJumpTrace = flattenedJumpTrace := by
  rfl

theorem erasePackingTrace_add :
    erasePackingTrace packedAddTrace = flattenedAddTrace := by
  rfl

theorem eraseDispatcherTrace_jump :
    eraseDispatcherTrace flattenedJumpTrace = semanticJumpTrace := by
  rfl

theorem eraseDispatcherTrace_add :
    eraseDispatcherTrace flattenedAddTrace = semanticAddTrace := by
  rfl

theorem summarizeVirtualTrace_jump :
    summarizeVirtualTrace semanticJumpTrace = canonicalZeroTrace := by
  rfl

theorem summarizeVirtualTrace_add :
    summarizeVirtualTrace semanticAddTrace = canonicalNonzeroTrace := by
  rfl

def packingStage : TraceRecoveryStage ProtectedVisible FlattenedVisible where
  admissible := packedAdmissible
  sourceAccepts := packedAccepts
  targetAccepts := flattenedAccepts
  traceMap := erasePackingTrace
  sound := by
    intro trace hadm _
    cases hadm with
    | inl hjump =>
        left
        simpa [packedAccepts, packedAdmissible, hjump] using erasePackingTrace_jump
    | inr hadd =>
        right
        simpa [packedAccepts, packedAdmissible, hadd] using erasePackingTrace_add

def flatteningStage : TraceRecoveryStage FlattenedVisible SemanticVisible where
  admissible := flattenedAdmissible
  sourceAccepts := flattenedAccepts
  targetAccepts := semanticAccepts
  traceMap := eraseDispatcherTrace
  sound := by
    intro trace hadm _
    cases hadm with
    | inl hjump =>
        left
        simpa [flattenedAccepts, flattenedAdmissible, hjump] using eraseDispatcherTrace_jump
    | inr hadd =>
        right
        simpa [flattenedAccepts, flattenedAdmissible, hadd] using eraseDispatcherTrace_add

def virtualizationStage : TraceRecoveryStage SemanticVisible CanonicalVisible where
  admissible := semanticAdmissible
  sourceAccepts := semanticAccepts
  targetAccepts := canonicalAccepts
  traceMap := summarizeVirtualTrace
  sound := by
    intro trace hadm _
    cases hadm with
    | inl hjump =>
        left
        simpa [semanticAccepts, semanticAdmissible, hjump] using summarizeVirtualTrace_jump
    | inr hadd =>
        right
        simpa [semanticAccepts, semanticAdmissible, hadd] using summarizeVirtualTrace_add

def packingFlatteningCompatibility :
    StageCompatibility packingStage flatteningStage where
  admissible := by
    intro trace hadm
    cases hadm with
    | inl hjump =>
        left
        simpa [hjump] using erasePackingTrace_jump
    | inr hadd =>
        right
        simpa [hadd] using erasePackingTrace_add
  acceptance := by
    intro trace _
    constructor <;> intro h
    · exact h
    · exact h

def flatteningVirtualizationCompatibility :
    StageCompatibility flatteningStage virtualizationStage where
  admissible := by
    intro trace hadm
    cases hadm with
    | inl hjump =>
        left
        simpa [hjump] using eraseDispatcherTrace_jump
    | inr hadd =>
        right
        simpa [hadd] using eraseDispatcherTrace_add
  acceptance := by
    intro trace _
    constructor <;> intro h
    · exact h
    · exact h

theorem packingStage_exact :
    exactTraceRecovery packingStage := by
  intro trace hadm
  constructor
  · intro h
    exact packingStage.sound hadm h
  · intro _
    exact hadm

theorem flatteningStage_exact :
    exactTraceRecovery flatteningStage := by
  intro trace hadm
  constructor
  · intro h
    exact flatteningStage.sound hadm h
  · intro _
    exact hadm

theorem virtualizationStage_exact :
    exactTraceRecovery virtualizationStage := by
  intro trace hadm
  constructor
  · intro h
    exact virtualizationStage.sound hadm h
  · intro _
    exact hadm

def protectedPipelineStage :
    TraceRecoveryStage ProtectedVisible CanonicalVisible :=
  composeTraceRecoveryStages
    (composeTraceRecoveryStages
      packingStage
      flatteningStage
      packingFlatteningCompatibility)
    virtualizationStage
    (compatible_after_composition
      packingStage
      flatteningStage
      virtualizationStage
      packingFlatteningCompatibility
      flatteningVirtualizationCompatibility)

theorem protectedPipeline_exact :
    exactTraceRecovery protectedPipelineStage := by
  exact three_stage_exact_trace_recovery
    packingStage
    flatteningStage
    virtualizationStage
    packingFlatteningCompatibility
    flatteningVirtualizationCompatibility
    packingStage_exact
    flatteningStage_exact
    virtualizationStage_exact

example :
    protectedPipelineStage.sourceAccepts packedJumpTrace ↔
      protectedPipelineStage.targetAccepts canonicalZeroTrace := by
  simpa [protectedPipelineStage, packedAccepts, packedAdmissible, canonicalAccepts,
    packedJumpTrace, canonicalZeroTrace, protectedPipeline_exact]
    using protectedPipeline_exact (trace := packedJumpTrace) (Or.inl rfl)

example :
    protectedPipelineStage.sourceAccepts packedAddTrace ↔
      protectedPipelineStage.targetAccepts canonicalNonzeroTrace := by
  simpa [protectedPipelineStage, packedAccepts, packedAdmissible, canonicalAccepts,
    packedAddTrace, canonicalNonzeroTrace, protectedPipeline_exact]
    using protectedPipeline_exact (trace := packedAddTrace) (Or.inr rfl)

end ObfuscationMath.Examples.LayeredProtectionCompositionToy
