import ObfuscationMath.Applied.VM.DispatcherSemanticProjection

namespace ObfuscationMath.Examples.DispatcherSemanticProjectionToy

open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Applied.VM.DispatcherPracticalQuotient
open ObfuscationMath.Applied.VM.WeakDispatcherQuotient
open ObfuscationMath.Applied.VM.DispatcherSemanticProjection

example :
    eraseDispatcherTrace hostJumpTrace = semanticJumpTrace :=
  erase_hostJumpTrace

example :
    eraseDispatcherTrace hostAddTrace = semanticAddTrace :=
  erase_hostAddTrace

example :
    graphAcceptsTrace dispatcherSemanticGraph
      WeakVMClass.pushZero semanticJumpTrace :=
  dispatcherSemanticGraph_accepts_jump_trace

example :
    graphAcceptsTrace dispatcherSemanticGraph
      WeakVMClass.pushNonzero semanticAddTrace :=
  dispatcherSemanticGraph_accepts_add_trace

example :
    graphAcceptsTrace vmGraph VMState.entryZeroClean hostJumpTrace ->
      graphAcceptsTrace dispatcherSemanticGraph
        (semanticClassOfState VMState.entryZeroClean) semanticJumpTrace := by
  intro htrace
  simpa [hostJumpTrace, semanticJumpTrace, erase_hostJumpTrace] using
    vmGraphAcceptsTrace_projects_to_semantic
      (src := VMState.entryZeroClean) (trace := hostJumpTrace) htrace

example :
    graphAcceptsTrace vmGraph VMState.entryNonzeroClean hostAddTrace ->
      graphAcceptsTrace dispatcherSemanticGraph
        (semanticClassOfState VMState.entryNonzeroClean) semanticAddTrace := by
  intro htrace
  simpa [hostAddTrace, semanticAddTrace, erase_hostAddTrace] using
    vmGraphAcceptsTrace_projects_to_semantic
      (src := VMState.entryNonzeroClean) (trace := hostAddTrace) htrace

example :
    graphAcceptsTrace dispatcherSemanticGraph
      (semanticClassOfState VMState.entryZeroClean) semanticJumpTrace :=
  entryZero_jump_trace_projects_to_semantic

example :
    graphAcceptsTrace dispatcherSemanticGraph
      (semanticClassOfState VMState.entryNonzeroClean) semanticAddTrace :=
  entryNonzero_add_trace_projects_to_semantic

example :
    semanticClassOfPracticalClass (practicalCandidate.classOf VMState.entryZeroClean) =
      semanticClassOfState VMState.entryZeroClean :=
  semanticClassOfPracticalClass_factors_state VMState.entryZeroClean

example :
    graphAcceptsTrace dispatcherSemanticGraph
      (semanticClassOfPracticalClass (practicalCandidateQuotient.classOf VMState.entryZeroClean))
      semanticJumpTrace :=
  practicalCandidateGraph_semantic_jump_trace

example :
    graphAcceptsTrace dispatcherSemanticGraph
      (semanticClassOfPracticalClass (practicalCandidateQuotient.classOf VMState.entryNonzeroClean))
      semanticAddTrace :=
  practicalCandidateGraph_semantic_add_trace

end ObfuscationMath.Examples.DispatcherSemanticProjectionToy
