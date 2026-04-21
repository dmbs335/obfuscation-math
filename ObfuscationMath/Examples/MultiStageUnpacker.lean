import ObfuscationMath.Applied.Packing.MultiStageUnpacker

namespace ObfuscationMath.Examples.MultiStageUnpacker

open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Applied.Packing.MultiStageUnpacker

example :
    graphTrace multiPackedHostGraph
      MultiPackedState.stubEntry firstRevealPrefix MultiPackedState.stage1OEP :=
  first_reveal_reaches_intermediate_oep

example :
    imageStageOf MultiPackedState.stage1OEP = MultiImageStage.intermediate :=
  first_reveal_not_yet_quiescent

example :
    graphTrace multiPackedHostGraph
      MultiPackedState.stubEntry fullRevealPrefix MultiPackedState.finalOEP :=
  eventual_final_quiescent_image

example :
    graphAcceptsTrace multiPackedHostGraph MultiPackedState.stubEntry
      (fullRevealPrefix ++ payloadBranchTrace) ->
    graphAcceptsTrace finalPayloadGraph FinalPayloadState.entry payloadBranchTrace := by
  intro htrace
  exact (multistage_branch_trace_exact.mp htrace)

example :
    graphAcceptsTrace multiPackedHostGraph MultiPackedState.stubEntry
      (fullRevealPrefix ++ payloadFallthroughTrace) ->
    graphAcceptsTrace finalPayloadGraph FinalPayloadState.entry payloadFallthroughTrace := by
  intro htrace
  exact (multistage_fallthrough_trace_exact.mp htrace)

end ObfuscationMath.Examples.MultiStageUnpacker
