# Failure Triage Checklist

This document turns the negative and boundary theorems into a practical
decision tree.

The central question is:

> Is this sample still inside the finite-quotient recovery regime?

## Regime 1: Unpacking Is Not Finished

Symptoms:

- the current landing is not quiescent
- future reveal or graph mutation is still possible
- different dumps from nearby times disagree structurally

Relevant results:

- `eventual_quiescent_image`
- `intermediate_oep_detection_is_not_enough`
- `finalOEP_is_certified_dump_point`
- `writePayload_mutates_revealed_graph`

Action:

- do not recover yet
- continue execution
- search for the first certified dump point

## Regime 2: Observation Policy Is Not Justified

Symptoms:

- an allegedly internal edge changes semantic class
- a supposedly visible edge has no exact semantic projection
- semantic edges appear with no `tau* ; visible ; tau*` realization

Relevant results:

- `ObservationPolicy`
- `observation_function_justified_by_policy`
- `dispatcher_tau_edge_is_semantic_stutter`
- `dispatcher_visible_edge_projects_exactly`
- `visible_as_tau_overmerge_witness_blocks_sound_local_policy`
- `tau_as_visible_undermerge_witness_blocks_sound_policy_for_graph`

Action:

- revise the classifier
- move misclassified edges from `tau` to visible
- or strengthen the semantic projection

Interpretation:

- if a real semantic change was hidden as `tau`, this is an over-merge witness
  blocking any sound local policy
- if a pure internal step was exposed as visible, this is an under-merge
  witness blocking soundness for the intended semantic graph

## Regime 3: Quotient Candidate Is Too Coarse

Symptoms:

- refinement keeps splitting classes
- same-class states have different projected successor lists
- handler or dispatcher behavior diverges inside one class

Relevant results:

- `finite_control_congruence_implies_cfg_recoverable`
- `finite_observational_congruence_implies_observable_recoverable`
- `ObservableMinimizationFixedPoint`
- `ObservableMinimizationCorrectness`

Action:

- add more control-relevant features
- common fixes are selector abstraction, stack shape, latent branch summary,
  or relevant flags

## Regime 4: The Sample Is Likely Recoverable

Symptoms:

- certified dump point exists
- observation policy is justified
- quotient stabilizes after refinement
- semantic projection is exact

Relevant results:

- `exact_cfg_recoverable_iff_finite_control_quotient_exists`
- `exact_observable_recoverable_iff_finite_observational_quotient_exists`
- `canonicalResidualTraceMachine_is_terminal`

Action:

- continue to canonical minimization
- then run semantic diff or reporting

## Regime 5: Data-Dependent Dispatch Is Escaping the Quotient

Symptoms:

- same anchor but endlessly many visible support variants
- visible successor labels or targets keep depending on payload data
- refinement never stabilizes because support families keep growing

Relevant results:

- `no_finite_observational_quotient_of_unbounded_observation_support_family`
- `DataDependentDispatchImpossible`

Action:

- try a stronger abstraction first
- if distinguishability keeps growing without bound, treat the sample as outside
  the finite observable quotient regime

## Regime 6: External Oracle Control Makes Exact Recovery Impossible

Symptoms:

- dispatch depends on server-delivered keys
- dispatch depends on hardware or environment state
- local control is fixed but external values keep changing visible support

Relevant results:

- `no_finite_observational_quotient_of_unbounded_oracle_support_family`
- `not_exact_observable_recoverable_of_unbounded_oracle_support_family`
- `ServerKeyDispatchImpossible`
- `HardwareOracleDispatchImpossible`

Action:

- either abstract the oracle down to a finite carrier
- or stop expecting exact finite recovery

## Regime 7: Self-Modification Has No Stable Semantic Hand-Off

Symptoms:

- writes continue to add new future edges after the chosen dump point
- revealed graph is not stable
- repeated recovery runs on later dumps produce strictly larger semantics

Relevant results:

- `writePayload_mutates_revealed_graph`
- `writePayload_adds_payload_edges`
- `writePayload_revealed_graph_recovers_future_traces`

Action:

- move the hand-off later
- require a reveal-stable certified dump point before semantic recovery

## Engineering Use

This checklist is meant to answer three practical questions:

1. Should the tool keep executing, refine more, or stop?
2. Is the blocker a missing feature or a genuine impossibility?
3. Is exact finite recovery still a realistic target?

The main operational value is that it separates:

- "we have not modeled enough yet"
- from
- "this sample is outside the theorem regime"
