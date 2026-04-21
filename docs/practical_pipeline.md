# Practical Deobfuscation Pipeline

This document turns the recent theorem stack into an engineering workflow.

The intended target is a protected binary that may combine:

- packing or staged unpacking
- control-flow flattening
- VM-style interpretation
- dispatcher noise
- junk or opaque structure

## Goal

Recover a canonical semantic object that is stable enough for:

- CFG recovery
- semantic trace recovery
- semantic diff
- failure triage

## Pipeline

### 1. Detect a valid dump point

Do not start from the first landing that looks like OEP.

Use the logic of:

- `eventual_quiescent_image`
- `final_oep_detection_enables_payload_recovery`
- `finalOEP_is_certified_dump_point`
- `detected_state_is_certified_dump_point`

Engineering rule:

- accept a dump point only if it is quiescent
- reject a landing if future reveal or graph mutation is still possible
- in multi-stage protectors, keep running until the first final certified dump
  point

### 2. Separate internal plumbing from visible behavior

Define a raw-step classifier:

- internal `tau` edges
- visible semantic edges

Then justify it with:

- `ObservationPolicy`
- `LocalObservationPolicyBuilder`
- `LocalObservationPolicyBuilder.toObservationPolicy`
- `observation_function_justified_by_policy`
- `observation_function_justified_by_local_rules`
- `dispatcher_tau_edge_is_semantic_stutter`
- `dispatcher_visible_edge_projects_exactly`

Engineering rule:

- start from local edge rules, not from a guessed global observation function
- classify an edge as internal only if it preserves the semantic projection
- classify an edge as visible only if it projects exactly to a semantic edge
- lift those local facts to a global policy only after the `tau*` closure proof
  is in place
- treat hidden semantic transitions as over-merge witnesses, not as harmless
  approximation noise
- treat spuriously visible helper or dispatcher edges as under-merge witnesses
  against the intended semantic graph

### 3. Build a practical quotient candidate

The candidate should retain only control-relevant features.

Typical features:

- current VM handler
- call-context summary
- dispatcher phase
- selector abstraction
- virtual stack shape
- latent branch summary
- relevant flags

This is the point of:

- `finite_control_congruence_implies_cfg_recoverable`
- `finite_observational_congruence_implies_observable_recoverable`
- `finite_dispatcher_faithful_quotient_implies_flattened_cfg_recoverable`

Engineering rule:

- keep as little state as possible
- but include every feature that changes visible successor class
- for virtualization obfuscation, do not use host basic blocks as the primary
  control carrier if the interpreter sits inside one dispatcher loop; project to
  current VM handler plus virtual-state summary instead
- for inter-procedural recovery, do not collapse a callee to one visible action
  when the return target depends on caller context; include a finite
  call-context summary in the quotient state

### 4. Refine until stable

Start from a coarse quotient candidate, then split when two states in the same
class produce different projected successors.

Use the refinement side of:

- `ObservableMinimizationCorrectness`
- `ObservableMinimizationFixedPoint`
- `ObservableMinimizationComplexity`
- `ObservableFeatureBasisCompletion`
- `ObservableHopcroftComplexity`

Engineering rule:

- refinement is the main search loop
- success means the candidate becomes stable
- non-stability means the quotient is still missing control-relevant features
- if the chosen feature basis is sufficient in the theorem sense, then the
  stable iterate is not just some stable quotient but the intended target
  quotient

### 5. Project from recovered host behavior to semantic behavior

Once the host-side quotient is stable, erase dispatcher and interpreter noise.

Use:

- `DispatcherSemanticProjection.dispatcherEdge_projects_to_semantic`
- `DispatcherSemanticProjection.vmGraphTrace_projects_to_semantic`
- `DispatcherSemanticProjection.practicalCandidateGraph_jump_trace_exact`
- `DispatcherSemanticProjection.practicalCandidateGraph_add_trace_exact`

Engineering rule:

- the host quotient is often only an intermediate artifact
- the real end product is the smaller semantic graph or residual machine

### 6. Compose stages end to end

For layered protectors, do not reason about packing, flattening, and
virtualization in isolation.

Use:

- `compose_exact_trace_recovery_stages`
- `three_stage_exact_trace_recovery`
- `compose_exact_transduction_layers`
- `three_stage_exact_transduction_recovery`

Engineering rule:

- each protection-removal layer should expose a precise trace map
- the whole pipeline is correct only when adjacent layers are compatible

### 7. Minimize to a canonical semantic target

After recovery and projection, minimize the result to a canonical residual
machine.

Use:

- `exact_observable_recoverable_iff_finite_observational_quotient_exists`
- `canonicalResidualTraceMachine_is_terminal`
- `canonicalResidualTraceMachine_stateCount_minimal`
- `traceQuotientUniversalWitnesses_are_isomorphic`

Engineering rule:

- do not stop at a merely workable quotient
- minimize to a canonical target before diffing or reporting

## Output Artifacts

A practical tool built from this pipeline should emit:

- certified dump point
- chosen observation policy
- stable practical quotient
- semantic graph
- canonical residual machine
- distinguishing traces for any semantic deltas

## Minimal Tool Architecture

One reasonable architecture is:

1. unpacking detector
2. dump certifier
3. observation classifier
4. quotient candidate generator
5. refinement engine
6. semantic projector
7. residual minimizer
8. semantic diff engine

## What Counts As Success

The strongest success condition is not just "some CFG was recovered."

The ideal outcome is:

- a certified final dump point was used
- the observation policy was justified
- the quotient stabilized
- the semantic projection was exact
- the resulting residual machine was canonical

That is the point where downstream diff and reporting become robust against
obfuscation noise.
