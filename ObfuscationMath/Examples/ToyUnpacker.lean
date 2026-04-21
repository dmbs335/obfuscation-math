import ObfuscationMath.Applied.Packing.ToyUnpacker

namespace ObfuscationMath.Examples.ToyUnpacker

open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Applied.Packing.ToyUnpacker

example :
    graphTrace packedHostGraph PackedState.stubEntry unpackingPrefix PackedState.oep :=
  eventual_quiescent_image

example :
    eraseUnpackingTrace (unpackingPrefix ++ payloadBranchTrace) = payloadBranchTrace :=
  erase_payloadBranchTrace

example :
    eraseUnpackingTrace (unpackingPrefix ++ payloadFallthroughTrace) = payloadFallthroughTrace :=
  erase_payloadFallthroughTrace

example :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry
      (unpackingPrefix ++ payloadBranchTrace) :=
  packedHostGraph_accepts_branch_trace

example :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry
      (unpackingPrefix ++ payloadFallthroughTrace) :=
  packedHostGraph_accepts_fallthrough_trace

example :
    graphAcceptsTrace payloadGraph PayloadState.entry payloadBranchTrace :=
  payloadGraph_accepts_branch_trace

example :
    graphAcceptsTrace payloadGraph PayloadState.entry payloadFallthroughTrace :=
  payloadGraph_accepts_fallthrough_trace

example :
    graphAcceptsTrace payloadGraph
      (payloadViewOfState PackedState.stubEntry) payloadBranchTrace := by
  simpa [erase_payloadBranchTrace] using
    packedAcceptsTrace_projects_to_payload
      (src := PackedState.stubEntry)
      (trace := unpackingPrefix ++ payloadBranchTrace)
      packedHostGraph_accepts_branch_trace

example :
    graphAcceptsTrace payloadGraph
      (payloadViewOfState PackedState.oep) payloadBranchTrace := by
  simpa using
    quiescent_payload_recoverable
      (src := PackedState.oep)
      (trace := payloadBranchTrace)
      rfl
      unpacked_oep_accepts_branch_trace

example :
    graphAcceptsTrace payloadGraph
      (payloadViewOfState PackedState.oep) payloadFallthroughTrace := by
  simpa using
    quiescent_payload_recoverable
      (src := PackedState.oep)
      (trace := payloadFallthroughTrace)
      rfl
      unpacked_oep_accepts_fallthrough_trace

example :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry
      (unpackingPrefix ++ payloadBranchTrace) ->
    graphAcceptsTrace payloadGraph PayloadState.entry payloadBranchTrace := by
  intro htrace
  simpa [erase_payloadBranchTrace] using
    stagewise_recoverability_after_unpacking
      (trace := payloadBranchTrace)
      htrace

example :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry
      (unpackingPrefix ++ payloadBranchTrace) <->
    graphAcceptsTrace payloadGraph PayloadState.entry payloadBranchTrace :=
  stagewise_branch_trace_exact

example :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry
      (unpackingPrefix ++ payloadFallthroughTrace) <->
    graphAcceptsTrace payloadGraph PayloadState.entry payloadFallthroughTrace :=
  stagewise_fallthrough_trace_exact

end ObfuscationMath.Examples.ToyUnpacker
