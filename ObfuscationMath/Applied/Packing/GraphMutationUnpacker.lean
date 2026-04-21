import ObfuscationMath.Applied.Packing.ToyUnpacker

namespace ObfuscationMath.Applied.Packing.GraphMutationUnpacker

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Applied.Packing.ToyUnpacker

def graphEdgeSubset [DecidableEq alpha] [DecidableEq vis]
    (left right : ObservableGraph alpha vis) : Prop :=
  forall {src : alpha} {act : vis} {dst : alpha},
    observableGraphHasEdge left src act dst ->
      observableGraphHasEdge right src act dst

inductive RevealedGraphStage where
  | sealed
  | written
  | quiescent
deriving DecidableEq, Repr

def revealedGraphStageOf : PackedState -> RevealedGraphStage
  | PackedState.stubEntry => RevealedGraphStage.sealed
  | PackedState.stubWritten => RevealedGraphStage.written
  | PackedState.stubResolved => RevealedGraphStage.written
  | PackedState.oep => RevealedGraphStage.quiescent
  | PackedState.payloadBranch => RevealedGraphStage.quiescent
  | PackedState.halt => RevealedGraphStage.quiescent

def revealedPayloadGraph : RevealedGraphStage -> ObservableGraph PayloadState PackedVisible
  | RevealedGraphStage.sealed => []
  | RevealedGraphStage.written => payloadGraph
  | RevealedGraphStage.quiescent => payloadGraph

def postWritePayloadPrefix : Trace PackedVisible :=
  [PackedVisible.resolveImports, PackedVisible.jumpOEP]

theorem writePayload_reaches_written_stage :
    graphTrace packedHostGraph
      PackedState.stubEntry [PackedVisible.writePayload] PackedState.stubWritten := by
  exact Exists.intro PackedState.stubWritten
    (And.intro
      (List.mem_cons_self _ _)
      rfl)

theorem writePayload_mutates_revealed_graph :
    graphEdgeSubset
      (revealedPayloadGraph RevealedGraphStage.sealed)
      (revealedPayloadGraph RevealedGraphStage.written) := by
  intro src act dst hedge
  cases hedge

theorem writePayload_adds_payload_edges
    {src : PayloadState} {act : PackedVisible} {dst : PayloadState} :
    observableGraphHasEdge payloadGraph src act dst ->
    Not (observableGraphHasEdge (revealedPayloadGraph RevealedGraphStage.sealed) src act dst) /\
      observableGraphHasEdge (revealedPayloadGraph RevealedGraphStage.written) src act dst := by
  intro hedge
  constructor
  · intro hsealed
    cases hsealed
  · simpa [revealedPayloadGraph] using hedge

theorem revealed_graph_stabilizes_at_quiescence :
    revealedPayloadGraph RevealedGraphStage.written =
      revealedPayloadGraph RevealedGraphStage.quiescent := rfl

theorem writePayload_revealed_graph_recovers_future_traces
    {trace : Trace PackedVisible} :
    graphAcceptsTrace packedHostGraph
      PackedState.stubWritten (postWritePayloadPrefix ++ trace) ->
    graphAcceptsTrace
      (revealedPayloadGraph RevealedGraphStage.written)
      PayloadState.entry (eraseUnpackingTrace trace) := by
  intro htrace
  simpa [postWritePayloadPrefix, revealedPayloadGraph, eraseUnpackingTrace] using
    packedAcceptsTrace_projects_to_payload
      (src := PackedState.stubWritten)
      (trace := postWritePayloadPrefix ++ trace)
      htrace

theorem graph_mutation_stagewise_recoverability_after_unpacking
    {trace : Trace PackedVisible} :
    graphAcceptsTrace packedHostGraph PackedState.stubEntry (unpackingPrefix ++ trace) ->
    graphAcceptsTrace
      (revealedPayloadGraph RevealedGraphStage.quiescent)
      PayloadState.entry (eraseUnpackingTrace trace) := by
  intro htrace
  simpa [revealedPayloadGraph] using
    stagewise_recoverability_after_unpacking
      (trace := trace)
      htrace

end ObfuscationMath.Applied.Packing.GraphMutationUnpacker
