import ObfuscationMath.Applied.Packing.MultiStageUnpackerDetection

namespace ObfuscationMath.Examples.MultiStageUnpackerDetection

open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Applied.Packing.MultiStageUnpacker
open ObfuscationMath.Applied.Packing.MultiStageUnpackerDetection

example :
    detectFirstFinalQuiescent? [] = none :=
  detectFirstFinalQuiescent_nil

example :
    detectFirstFinalQuiescent? firstRevealPrefix = none :=
  detectFirstFinalQuiescent_after_first_reveal

example :
    detectFirstFinalQuiescent? fullRevealPrefix = some MultiPackedState.finalOEP :=
  detectFirstFinalQuiescent_at_final_oep

example :
    detectFirstFinalQuiescent? (fullRevealPrefix ++ payloadBranchTrace) =
      some MultiPackedState.finalOEP :=
  detectFirstFinalQuiescent_branch_trace

example :
    detectFirstFinalQuiescent? (fullRevealPrefix ++ payloadFallthroughTrace) =
      some MultiPackedState.finalOEP :=
  detectFirstFinalQuiescent_fallthrough_trace

example :
    graphAcceptsTrace multiPackedHostGraph MultiPackedState.stubEntry
      (fullRevealPrefix ++ payloadBranchTrace) ->
    graphAcceptsTrace finalPayloadGraph FinalPayloadState.entry payloadBranchTrace := by
  intro htrace
  simpa [erase_multistage_payloadBranchTrace] using
    final_oep_detection_enables_payload_recovery
      (trace := payloadBranchTrace)
      detectFirstFinalQuiescent_branch_trace
      htrace

example :
    graphAcceptsTrace multiPackedHostGraph MultiPackedState.stubEntry
      (fullRevealPrefix ++ payloadFallthroughTrace) ->
    graphAcceptsTrace finalPayloadGraph FinalPayloadState.entry payloadFallthroughTrace := by
  intro htrace
  simpa [erase_multistage_payloadFallthroughTrace] using
    final_oep_detection_enables_payload_recovery
      (trace := payloadFallthroughTrace)
      detectFirstFinalQuiescent_fallthrough_trace
      htrace

end ObfuscationMath.Examples.MultiStageUnpackerDetection
