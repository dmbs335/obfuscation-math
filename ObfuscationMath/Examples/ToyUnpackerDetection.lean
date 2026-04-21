import ObfuscationMath.Applied.Packing.ToyUnpackerDetection

namespace ObfuscationMath.Examples.ToyUnpackerDetection

open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Applied.Packing.ToyUnpacker
open ObfuscationMath.Applied.Packing.ToyUnpackerDetection

example :
    detectFirstQuiescent? [] = none :=
  detectFirstQuiescent_nil

example :
    detectFirstQuiescent? [PackedVisible.writePayload] = none :=
  detectFirstQuiescent_after_write

example :
    detectFirstQuiescent? [PackedVisible.writePayload, PackedVisible.resolveImports] = none :=
  detectFirstQuiescent_after_resolve

example :
    detectFirstQuiescent? unpackingPrefix = some PackedState.oep :=
  detectFirstQuiescent_at_oep

example :
    detectFirstQuiescent? (unpackingPrefix ++ payloadBranchTrace) = some PackedState.oep :=
  detectFirstQuiescent_branch_trace

example :
    detectFirstQuiescent? (unpackingPrefix ++ payloadFallthroughTrace) = some PackedState.oep :=
  detectFirstQuiescent_fallthrough_trace

example :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry (unpackingPrefix ++ payloadBranchTrace) ->
      graphAcceptsTrace payloadGraph PayloadState.entry payloadBranchTrace := by
  intro htrace
  simpa [erase_payloadBranchTrace] using
    oep_detection_enables_payload_recovery
      (trace := payloadBranchTrace)
      detectFirstQuiescent_branch_trace
      htrace

example :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry (unpackingPrefix ++ payloadFallthroughTrace) ->
      graphAcceptsTrace payloadGraph PayloadState.entry payloadFallthroughTrace := by
  intro htrace
  simpa [erase_payloadFallthroughTrace] using
    oep_detection_enables_payload_recovery
      (trace := payloadFallthroughTrace)
      detectFirstQuiescent_fallthrough_trace
      htrace

end ObfuscationMath.Examples.ToyUnpackerDetection
