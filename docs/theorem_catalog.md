# Theorem Catalog

## Core theorem names

- `recovered_successors_sound`
  Every recovered successor edge corresponds to a concrete one-step transition.

- `recovered_successors_complete`
  Under representative coverage and control-faithfulness, every semantic
  abstract edge is recovered from the representative-based construction.

- `recovered_successors_exact`
  The representative-based successor list matches the semantic edge relation.

- `recovered_graph_exact`
  Membership in the finite recovered graph is equivalent to the semantic
  abstract edge relation.

- `finite_control_faithful_abstraction_implies_cfg_recoverable`
  The flagship result: a finite, control-faithful abstraction yields exact CFG
  recoverability at the abstract control level.

- `finite_control_congruence_implies_cfg_recoverable`
  The quotient-level generalization: a finite control congruence yields exact
  recovery of the quotient CFG.

- `congruenceOfAbstraction`
  Builds the induced control congruence from a function-based abstraction.

- `abstraction_recoverability_is_congruence_recoverability`
  Shows the original abstraction theorem is subsumed by the congruence theorem.

- `reachable_exploration_terminates`
  The bounded worklist closure always terminates because it recurses on finite
  fuel equal to the size of the abstract control-state universe.

- `FiniteControlQuotientWitness`
  A finite control quotient presented without representatives or a recovery
  algorithm, using only a finite class map, a class block map, and a class next
  map.

- `finiteControlRecoverable`
  Global recoverability stated as existence of a finite control congruence.

- `exactCfgRecoverable`
  Global exact recoverability stated as existence of a congruence whose
  representative-based recovered graph is exact.

- `finiteControlQuotientExists`
  Existence of a finite control quotient witness.

- `quotientWitnessOfCongruence`
  Turns a control congruence into a finite control quotient witness.

- `congruenceOfQuotientWitness`
  Turns a finite control quotient witness back into a control congruence.

- `exact_cfg_recoverable_iff_finite_control_quotient_exists`
  The flagship equivalence: exact CFG recoverability is equivalent to existence
  of a finite control quotient witness.

## Assumptions used by the flagship theorem

- deterministic concrete small-step semantics
- finite block carrier
- finite abstract state carrier
- every realized abstract control state has a representative in the finite
  representative set
- control-faithfulness of the abstraction

## Assumptions used by the congruence theorem

- deterministic concrete small-step semantics
- finite quotient carrier
- every realized quotient class has a representative
- same-class states agree on the current block
- same-class states have the same projected one-step successor

## Intended reading

The theorem proves exact recovery of the **abstract control graph** induced by
the chosen abstraction. It does not attempt solver-complete feasible-path
recovery for arbitrary infinite-state programs.

## Observational quotient theorem names

- `recovered_observable_successors_sound`
  Every recovered visible successor edge corresponds to a semantic visible edge.

- `recovered_observable_successors_complete`
  Under representative coverage and observational faithfulness, every semantic
  visible edge is recovered from the representative-based construction.

- `recovered_observable_successors_exact`
  The representative-based visible successor list matches the semantic visible
  edge relation.

- `recovered_observable_graph_exact`
  Membership in the finite recovered observable graph is equivalent to the
  semantic visible edge relation.

- `finite_observational_congruence_implies_observable_recoverable`
  A finite observational congruence yields exact recovery of the observable
  quotient graph.

- `finite_dispatcher_faithful_quotient_implies_flattened_cfg_recoverable`
  A finite dispatcher-faithful quotient yields exact recovery of the flattened
  semantic CFG.

- `finite_dispatcher_faithful_quotient_implies_flattened_trace_recoverable`
  The same dispatcher-faithful quotient also recovers the flattened visible
  trace language.

- `finite_call_context_faithful_abstraction_implies_global_cfg_recoverable`
  A finite call-context-faithful abstraction yields exact recovery of the
  inter-procedural global quotient graph.

- `InterproceduralQuotientToy.point_only_control_faithfulness_impossible`
  A toy witness showing that current point alone is not enough when one callee
  returns to different caller continuations.

- `InterproceduralQuotientToy.global_cfg_has_left_return_edge`
  The global quotient keeps the left return from the shared callee exit.

- `InterproceduralQuotientToy.global_cfg_has_right_return_edge`
  The same for the right return, showing that the quotient separates return
  contexts rather than collapsing them into one callee summary edge.

- `tau_classification_sound_of_local_policy`
  Any edge classified as internal `tau` must preserve the semantic projection
  under a sound local observation policy.

- `visible_classification_sound_of_local_policy`
  Any edge classified as visible must project to a semantic edge under a sound
  local observation policy.

- `visible_as_tau_overmerge_witness_blocks_sound_local_policy`
  A single hidden semantic change blocks any sound local observation policy;
  this is the formal over-merge witness theorem.

- `tau_as_visible_undermerge_witness_blocks_sound_policy_for_graph`
  A single spuriously visible internal edge blocks soundness for the intended
  semantic graph; this is the formal under-merge witness theorem.

- `ObservationPolicySoundnessToy.api_resolve_hidden_as_tau_blocks_sound_local_policy`
  A toy API-resolve failure witness showing that hiding a real semantic phase
  change as `tau` blocks any sound local observation policy.

- `ObservationPolicySoundnessToy.internal_helper_marked_visible_blocks_sound_policy`
  A toy under-merge witness showing that spuriously visible helper edges block
  soundness for the intended semantic graph.

- `compose_trace_recovery_stages`
  Two sound recovery stages compose into one sound end-to-end recovery theorem.

- `compose_exact_trace_recovery_stages`
  Two exact recovery stages compose into one exact end-to-end recovery theorem.

- `three_stage_exact_trace_recovery`
  Three exact recovery stages compose into one exact pipeline theorem, matching
  the intended unpacking, de-flattening, and de-virtualization use case.

- `graphTraceRecoveryStage`
  Lifts graph-and-entry-state recovery theorems into the generic composition
  interface.

- `LayeredProtectionCompositionToy.protectedPipeline_exact`
  A concrete three-stage toy witness showing that unpacking, de-flattening, and
  de-virtualization can be assembled into one exact end-to-end trace theorem.

- `DispatcherSemanticProjection.practicalCandidateGraph_jump_trace_exact`
  The practical VM quotient and the semantic dispatcher-erased graph agree
  exactly on the jump path.

- `DispatcherSemanticProjection.practicalCandidateGraph_add_trace_exact`
  The same exactness statement for the add path.

- `ModuleBackedCompositionToy.moduleBackedProtectedPipeline_exact`
  A module-backed three-stage witness that composes a packed wrapper, the real
  practical VM quotient, and the real semantic projection into one exact
  protected-to-semantic trace theorem.

- `MultiStageModuleBackedCompositionToy.multiStageModuleBackedProtectedPipeline_exact`
  A staged-reveal extension of the module-backed pipeline: a final quiescent
  OEP is reached through two reveal rounds, and the exposed protected VM payload
  is then recovered exactly through the existing quotient and semantic
  projection layers.

- `MultiStageModuleBackedDetectionToy.zeroStage1OEP_is_not_certified_dump_point`
  The first landing after stage-1 reveal is not yet a valid dump point because
  future reveal actions remain reachable.

- `MultiStageModuleBackedDetectionToy.detected_zero_dump_point_enables_semantic_recovery`
  If the detector identifies the zero-path final dump point, that state is
  certified and the downstream semantic jump recovery theorem follows.

- `MultiStageModuleBackedDetectionToy.detected_nonzero_dump_point_enables_semantic_recovery`
  The same certified-dump-to-semantic-recovery bridge for the nonzero path.

- `FiniteObservationalQuotientWitness`
  A finite observational quotient presented directly by a class map, an anchor
  map, and a class-level visible successor relation.

- `finiteObservationalRecoverable`
  Observable recoverability stated as existence of a finite observational
  congruence.

- `exactObservableRecoverable`
  Exact observable recoverability stated as existence of a congruence whose
  recovered observable graph is exact.

- `finiteObservationalQuotientExists`
  Existence of a finite observational quotient witness.

- `quotientWitnessOfObservationalCongruence`
  Turns an observational congruence into a finite observational quotient
  witness.

- `congruenceOfObservationalQuotientWitness`
  Turns a finite observational quotient witness back into an observational
  congruence.

- `exact_observable_recoverable_iff_finite_observational_quotient_exists`
  The observational flagship equivalence: exact observable recoverability is
  equivalent to existence of a finite observational quotient witness.

- `observable_reachable_exploration_terminates`
  The bounded worklist closure also terminates for the observational quotient.

## Assumptions used by the observational quotient theorem

- finite observational quotient carrier
- every realized observational class has a representative
- same-class states agree on the current observational anchor
- same-class states have the same projected visible successors once internal
  mechanics have been hidden by `observe`

## Observational reading

The observational theorem pushes the same idea one level higher: it proves exact
recovery of a finite **observable quotient graph**, which is the right target
once junk behavior and interpreter noise have already been hidden.

## Weak observation bridge names

- `tauClosure`
  The finite `tau*` closure computed from a `tau`-labeled small-step machine.

- `weakObserve`
  The derived weak observation relation computed as `tau* ; visible ; tau*`.

- `toObservationMachine`
  Repackages a weak-step machine as an observation machine by using the derived
  weak observation function.

- `finite_tau_labeled_congruence_implies_observable_recoverable`
  Shows that the existing observational quotient theorem applies unchanged once
  visible behavior is derived from a `tau`-labeled semantics.

## Handler-level VM names

- `HandlerMachine`
  A deterministic interpreter-level machine whose control carrier is the
  current VM handler rather than the current host basic block.

- `toMachine`
  Repackages a handler machine as the existing deterministic machine interface
  by treating handlers as the block carrier.

- `HandlerAbstraction`
  A control-faithful abstraction over a handler machine.

- `finite_handler_control_faithful_abstraction_implies_handler_cfg_recoverable`
  The handler-level flagship: a finite control-faithful abstraction over VM
  handlers yields exact handler CFG recoverability.

- `host_basic_block_graph_has_self_edge`
  In the toy giant-dispatch interpreter, the host basic-block graph only sees a
  self-edge on the dispatcher loop.

- `host_basic_block_graph_has_halt_edge`
  The same host graph also sees only the dispatcher-to-halt edge.

- `handler_cfg_has_push_zero_to_jumpZero`
  The handler-level CFG distinguishes the zero branch of the `pushLit` handler.

- `handler_cfg_has_push_nonzero_to_add`
  The handler-level CFG also distinguishes the nonzero branch of the same
  handler into the `add` handler.

## Observation-function justification names

- `ObservationPolicy`
  The formal criterion for when a raw step classifier is allowed to induce an
  observation function: `tau` closure must preserve semantic projection,
  classified-visible edges must project to semantic edges, and every semantic
  edge must be realized after finite overhead.

- `tau_closure_preserves_projection_of_tau_step_stutter`
  Local semantic-stutter facts for individual classified `tau` steps lift to
  the global `tau*` closure.

- `LocalObservationPolicyBuilder`
  A practical policy builder that asks only for local `tau`-step stutter,
  local visible-step projection, and semantic-edge realization.

- `LocalObservationPolicyBuilder.toObservationPolicy`
  Packages those local facts into a full global `ObservationPolicy`.

- `projected_weakObserve_exact`
  The core exactness theorem for classified observation extraction.

- `observation_function_justified_by_policy`
  User-facing wrapper theorem: once an observation policy is supplied, the
  extracted observation function matches the semantic graph exactly.

- `observation_function_justified_by_local_rules`
  The same user-facing exactness theorem, but starting from the local builder
  interface rather than a hand-supplied global policy.

- `DispatcherSemanticProjection.dispatcher_tau_edge_is_semantic_stutter`
  In the dispatcher VM toy, any edge classified as internal noise preserves the
  semantic state.

- `DispatcherSemanticProjection.dispatcher_visible_edge_projects_exactly`
  In the dispatcher VM toy, any edge classified as visible projects to the
  corresponding semantic edge exactly.

## KAT rewrite names

- `KatExpr`
  A small KAT syntax with zero, one, tests, atoms, union, sequencing, and star.

- `KatModel`
  Interprets tests as state predicates and atoms as binary relations.

- `KatHolds`
  The path semantics of a KAT expression in a chosen model.

- `guardedAtom`
  The common guarded-step idiom `test q ; atom a ; test q'`.

- `katHolds_congr`
  If two models agree pointwise on tests and atoms, every KAT expression has
  the same semantics in both models.

- `projectedObservationKATModel`
  Interprets an action atom by the already derived weak observation relation.

- `semanticProjectionKATModel`
  Interprets the same action atom by the semantic graph induced by the
  observation policy.

- `projected_observation_atom_exact`
  Host-side weak observation and semantic-graph interpretation agree on each
  visible atom.

- `projected_observation_kat_exact`
  The pointwise atom exactness theorem lifted to arbitrary KAT expressions.

- `guarded_observation_rewrite_exact`
  The standard guarded rewrite `test q ; atom a ; test q'` is exact between the
  host observation model and the semantic projection model.

## Transduction composition names

- `DeterministicTransducer`
  A stateful trace transformer with an initial state and one-step output rule.

- `run`
  Runs a transducer on a whole trace.

- `compose`
  Composes two transducers by feeding the output trace of the first into the
  second.

- `run_compose`
  Running the composed transducer is equivalent to running the first transducer
  and then the second.

- `TransductionProtectionLayer`
  A protection-removal layer whose trace map is realized by a deterministic
  transducer.

- `toTraceRecoveryStage`
  Forgets the transducer implementation and views the layer as an ordinary trace
  recovery stage.

- `composeTransductionProtectionLayers`
  Composes two transduction-backed protection layers.

- `compose_exact_transduction_layers`
  Exactness is preserved under composition of two transduction-backed layers.

- `three_stage_exact_transduction_recovery`
  The transduction-backed analog of the three-stage exact recovery theorem.

- `LayeredProtectionTransductionToy.protectedPipelineTransduction_exact`
  A concrete packing -> flattening -> virtualization toy witness where all
  three layers are realized by explicit deterministic transducers.

## Impossibility characterization names

- `controlSignature`
  The local control invariant `(current block, next block summary)` that every
  finite control quotient class must preserve.

- `control_signature_family_cardinality_bound`
  Any family of pairwise control-signature-distinguishable states has size at
  most the number of quotient classes.

- `no_finite_control_quotient_of_unbounded_control_signature_family`
  If such distinguishable families exist with arbitrarily large size, then no
  finite control quotient exists.

- `anchorProjectedObserve`
  The one-step visible support projected to target anchors.

- `observationSupportEquivalent`
  The quotient-invariant observational notion of indistinguishability: same
  current anchor and the same anchor-projected visible support.

- `observation_support_family_cardinality_bound`
  Any family of pairwise observation-support-distinguishable states has size at
  most the number of observational quotient classes.

- `no_finite_observational_quotient_of_unbounded_observation_support_family`
  Arbitrarily large observation-support families rule out finite observational
  quotients.

- `OracleObservationMachine`
  An observation machine whose concrete state is split into a local control part
  and an explicit oracle/environment component.

- `hasUnboundedOracleSupportFamily`
  There is some fixed local control anchor whose oracle values produce
  arbitrarily large pairwise distinguishable support families.

- `oracle_support_family_implies_unbounded_observation_support_family`
  Oracle-driven distinguishability lifts directly to the general impossibility
  theorem on observation-support families.

- `no_finite_observational_quotient_of_unbounded_oracle_support_family`
  If an external oracle keeps generating new control-relevant distinctions, no
  finite observational quotient exists.

- `not_exact_observable_recoverable_of_unbounded_oracle_support_family`
  The same oracle growth condition rules out exact observable recoverability.

- `DataDependentDispatchImpossible.data_dependent_dispatch_has_unbounded_observation_support_family`
  The toy data-dependent dispatcher exposes an unbounded observational family.

- `DataDependentDispatchImpossible.dispatch_states_not_observationSupportEquivalent`
  Different dispatch payloads force different observation support.

- `ServerKeyDispatchImpossible.server_key_dispatch_has_unbounded_oracle_support_family`
  A server-provided key can be modeled as an external oracle that makes the
  dispatcher support unbounded.

- `HardwareOracleDispatchImpossible.hardware_dispatch_has_unbounded_oracle_support_family`
  A hardware-dependent dispatch value yields the same impossibility pattern.

## Assumptions used by the weak observation layer

- finite concrete state carrier for bounded `tau` closure
- decidable equality on concrete states so the finite worklist closure can
  deduplicate visited states
- visible behavior is derived using `tau* ; visible ; tau*`

## Trace recoverability names

- `graphTrace`
  Finite visible traces recognized by the recovered observable graph.

- `semanticTrace`
  Finite visible traces recognized by the semantic observable transition
  relation.

- `recovered_observable_trace_exact`
  Exactness lifts from one-step observable edges to finite visible traces.

- `recovered_trace_language_exact`
  The recovered graph and the semantic quotient accept the same finite visible
  trace language from each start class.

- `finite_tau_labeled_congruence_implies_trace_recoverable`
  The trace-level bridge for `tau`-labeled semantics.

## Coinductive trace names

- `CoTrace`
  An infinite visible trace represented as a stream `Nat -> alpha`.

- `cotracePrefix`
  The finite prefix of length `n` cut from a coinductive trace.

- `ObservableSystem`
  A relation-based observable transition system with no finite-carrier
  requirement.

- `systemTrace`
  Finite trace realization over a relation-based observable system.

- `systemAcceptsCoTracePrefixes`
  A coinductive trace is accepted when every finite prefix is realizable.

- `traceEquivalentUnderSystem`
  Finite-trace equivalence for arbitrary observable systems.

- `coTraceEquivalentUnderSystem`
  Equality of accepted finite prefixes for every coinductive trace.

- `ObservableSystemBisimulation`
  A bisimulation relation over arbitrary observable systems.

- `bisimilar_states_have_same_finite_trace_language_system`
  Bisimilar states in arbitrary observable systems accept the same finite trace
  language.

- `finite_trace_equivalence_implies_cotrace_equivalence`
  Finite-trace equivalence already determines the full coinductive prefix
  language.

- `bisimilar_states_have_same_cotrace_prefix_language`
  Bisimilar states accept exactly the same finite prefixes of every infinite
  visible trace.

- `graphAsObservableSystem`
  Repackages a finite observable graph as a relation-based observable system.

- `graph_bisimilar_nodes_have_same_cotrace_prefix_language`
  The coinductive prefix theorem specialized back to the existing observable
  graph layer.

## Bisimulation names

- `ObservableBisimulation`
  A labeled forward/backward matching relation between two observable graphs.

- `converse_is_bisimulation`
  The converse of a bisimulation is again a bisimulation.

- `traceEquivalentUnder`
  Two start nodes accept the same finite visible trace language.

- `bisimulation_preserves_trace_left_to_right`
  A bisimulation transports finite traces from the left graph to the right.

- `bisimulation_preserves_trace_right_to_left`
  A bisimulation transports finite traces from the right graph to the left.

- `bisimilar_nodes_have_same_trace_language`
  Bisimilar nodes accept exactly the same finite visible trace language.

## Quotient minimization names

- `ObservableGraphQuotient`
  A finite quotient package for an observable graph, consisting of a class map,
  representatives, and class-faithful projected visible successors.

- `graphSuccessors`
  The outgoing visible successor list of a node in a finite observable graph.

- `projectedSuccessors`
  The outgoing visible successors of a node after projecting targets to quotient
  classes.

- `quotientGraph`
  The finite observable graph induced by the quotient representatives.

- `quotient_relation_is_bisimulation`
  The canonical map from original states to quotient classes is an observable
  bisimulation.

- `quotient_map_preserves_trace_language`
  Every original node and its quotient class accept the same finite visible
  trace language.

## Algorithmic minimization names

- `FiniteObservableGraph`
  A finite observable graph together with an explicit finite node carrier.

- `ObservablePartition`
  A partition candidate on the finite node carrier.

- `partitionSignature`
  The outgoing visible successor signature of a node relative to a partition.

- `StablePartition`
  A partition where same-class nodes have identical projected visible successor
  signatures.

- `oneClassPartition`
  The coarsest starting partition.

- `refinePartition`
  The one-step partition refinement operation.

- `iterateRefinement`
  A bounded refinement loop over the finite node carrier.

- `minimizationCandidate`
  The default bounded refinement candidate.

- `PartitionRefines`
  A refinement order: every class of the finer partition lies inside a class of
  the coarser partition.

- `SamePartitionRelation`
  Two partitions induce the same equivalence relation on concrete states.

- `iterateRefinement_refines`
  Every bounded refinement iterate is finer than the partition it started from.

- `stablePartition_iff_refinement_fixedPoint`
  Stability is equivalent to one more refinement step preserving the partition
  relation exactly.

- `iterateRefinement_stable_of_stable`
  Once a partition is stable, further refinement iterations remain stable.

- `iterateRefinement_sameRelation_of_stable`
  Once a partition is stable, further refinement iterations no longer change
  the induced partition relation.

- `sameClassPairCount`
  The ordered-pair progress measure used for refinement complexity: how many
  node pairs still lie in the same partition class.

- `sameClassPairCount_le_square`
  The same-class pair count is bounded by the square of the finite node count.

- `sameClassPairCount_strict_drop_of_unstable`
  Every unstable refinement step strictly decreases the same-class pair count.

- `exists_stable_iterateRefinement_within_pairCount`
  Any starting partition stabilizes within at most its current same-class pair
  count.

- `exists_stable_iterateRefinement_within_quadratic_rounds`
  Starting from the one-class partition, some stable iterate is reached within
  quadratic many rounds.

- `quadratic_round_refinement_stable`
  Running the current refinement loop for `nodes.length * nodes.length` rounds
  is enough to guarantee stability.

- `FeatureBasisSufficient`
  The true target quotient can be obtained by further splitting the chosen
  feature basis partition.

- `feature_basis_sufficient_refines_iterates`
  If a stable target quotient is representable by further splitting the basis,
  every refinement iterate from that basis still remains coarser than the
  target.

- `feature_basis_sufficient_sameRelation_of_coarsest_stable_if_iterate_stable`
  If the target quotient is coarsest stable and a basis-driven iterate becomes
  stable, that iterate already has the same partition relation as the target.

- `feature_basis_sufficient_sameRelation_within_pairCount`
  A sufficient basis reaches the target quotient within the same pair-count
  round bound that guarantees stability.

- `feature_basis_sufficient_sameRelation_within_quadratic_rounds`
  The same completion theorem lifted to the quadratic round bound over the
  finite node carrier.

- `feature_basis_sufficient_finds_trace_quotient_if_iterate_stable`
  Trace-quotient specialization of the completion theorem.

- `feature_basis_sufficient_finds_trace_quotient_within_pairCount`
  Pair-count bounded recovery of the true trace quotient from a sufficient
  feature basis.

- `feature_basis_sufficient_finds_trace_quotient_within_quadratic_rounds`
  Quadratic-round bounded recovery of the true trace quotient from a sufficient
  feature basis.

## Hopcroft-style complexity names

- `SmallerHalfChargeTrace`
  An abstract charge trace for one edge or state under the smaller-half
  splitter rule.

- `HopcroftWorklistWitness`
  A finite collection of edge-charge traces together with a global state-count
  bound.

- `hopcroftChargeBudget`
  The per-trace logarithmic budget `stateCount.log2 + 1`.

- `smaller_half_charge_budget_step`
  If a charge moves into a class of size at most half the previous one, one
  unit of logarithmic budget is consumed.

- `smaller_half_trace_length_le_log_budget`
  Any one smaller-half charge trace has length at most `log2 n + 1`.

- `smaller_half_trace_length_le_global_budget`
  The same logarithmic bound lifted to a global state-count ceiling.

- `total_charge_cost_le_length_mul_bound`
  If each trace is bounded by a common budget, total charge cost is bounded by
  `number_of_traces * budget`.

- `hopcroft_trace_cost_le_budget`
  Each trace in a Hopcroft worklist witness respects the logarithmic budget.

- `hopcroft_total_charge_cost_le_edgeCount_mul_log_stateCount`
  The abstract smaller-half charging argument yields an `O(m log n)`-shaped
  total cost bound.

- `CoarsestStablePartition`
  A stable partition that is coarser than every other stable partition.

- `stable_partition_refines_minimizationCandidate`
  Every stable partition refines the bounded minimization candidate.

- `minimizationCandidate_coarsest_if_stable`
  If the bounded minimization candidate is stable, then it is the coarsest
  stable partition.

- `coarsest_stable_partition_unique`
  Two coarsest stable partitions induce the same partition relation.

- `stateTraceEquivalent`
  Two concrete states accept exactly the same finite visible trace language.

- `TraceCharacterizingPartition`
  A partition that identifies every pair of trace-equivalent states.

- `TraceQuotientPartition`
  A stable partition whose classes coincide with finite visible trace
  equivalence.

- `stable_partition_sameClass_implies_traceEquivalent`
  Same-class states in a stable partition necessarily have the same finite
  visible trace language.

- `trace_quotient_partition_exact`
  A trace-quotient partition identifies exactly the trace-equivalent states.

- `trace_quotient_partition_is_coarsest`
  Any stable partition that captures trace equivalence is automatically the
  coarsest stable partition.

- `trace_quotient_partition_unique`
  Any two trace-quotient partitions induce the same partition relation.

- `RealizedStableGraphIsomorphism`
  An edge-preserving bijection between the realized quotient graphs induced by
  two stable partitions.

- `same_relation_stable_partitions_are_isomorphic`
  Stable partitions with the same induced concrete-state relation yield
  isomorphic realized quotient graphs.

- `trace_quotient_partitions_are_isomorphic`
  Any two trace-quotient partitions yield isomorphic realized quotient graphs.

- `RealizedStableGraphHomomorphism`
  A surjective edge-preserving map from one realized stable quotient graph onto
  another.

- `refinement_stable_partitions_factor`
  If `p` is coarser than `q`, then the realized quotient graph of `q` factors
  onto the realized quotient graph of `p`.

- `stable_partition_factors_through_coarsest`
  Every stable partition factors onto any coarsest stable partition.

- `stable_partition_factors_through_minimizationCandidate`
  If the bounded minimization candidate is stable, every stable partition
  factors onto its realized quotient graph.

- `TerminalStableQuotient`
  A stable quotient that receives a surjective edge-preserving factor map from
  every other stable quotient.

- `terminalStableQuotientFactor`
  Extracts the canonical factor map from a terminal stable quotient to any
  given stable quotient source.

- `coarsest_stable_partition_is_terminal`
  Every coarsest stable partition satisfies the terminal universal property.

- `trace_quotient_partition_is_terminal`
  Every trace quotient is terminal among stable quotients.

- `minimizationCandidate_is_terminal_if_stable`
  A stable bounded minimization candidate is terminal among stable quotients.

- `TraceQuotientUniversalWitness`
  A finite partition that is exact for trace equivalence and terminal among
  stable quotients.

- `finiteTraceEquivalenceQuotientExists`
  Existence of a finite trace-equivalence quotient witness.

- `traceQuotientUniversalWitnessOfPartition`
  Turns a trace quotient partition into the corresponding universal witness.

- `partitionOfTraceQuotientUniversalWitness`
  Recovers a trace quotient partition from the universal witness package.

- `finite_trace_equivalence_quotient_exists_iff_trace_quotient_partition_exists`
  Existence of a finite trace-equivalence quotient witness is equivalent to
  existence of a trace quotient partition.

- `traceQuotientUniversalWitness_sameRelation`
  Any two universal witnesses induce the same concrete-state partition
  relation.

- `traceQuotientUniversalWitnesses_are_isomorphic`
  Any two universal witnesses yield isomorphic realized quotient graphs.

- `residualTraceLanguage`
  The residual finite visible trace language of a concrete state.

- `stateTraceEquivalent_iff_residualTraceLanguage_eq`
  Two states are trace-equivalent exactly when their residual trace languages
  are equal.

- `ResidualTraceCharacterizingPartition`
  A partition that identifies every pair of states with the same residual trace
  language.

- `ResidualTraceQuotientPartition`
  A stable partition whose classes coincide with residual trace languages.

- `ResidualTraceQuotientUniversalWitness`
  A finite partition that is exact for residual trace-language equality and
  terminal among stable quotients.

- `finiteResidualTraceQuotientExists`
  Existence of a finite residual trace quotient witness.

- `finite_residual_trace_quotient_exists_iff_residual_trace_quotient_partition_exists`
  Existence of a residual trace quotient witness is equivalent to existence of
  a residual trace quotient partition.

- `finite_residual_trace_quotient_exists_iff_finite_trace_equivalence_quotient_exists`
  The residual-language witness view is equivalent to the earlier trace
  quotient witness view.

- `residualTraceQuotientUniversalWitnesses_are_isomorphic`
  Any two residual trace quotient witnesses yield isomorphic realized quotient
  graphs.

- `classResidualTraceLanguage`
  The residual trace language represented by a realized quotient class.

- `residualDerivative`
  The one-symbol derivative of a residual trace language.

- `class_residual_derivative_exact`
  The derivative of a realized class language is exactly covered by the outgoing
  quotient-graph successors for that symbol.

- `ResidualTraceMachine`
  A machine whose states carry residual trace languages and whose transitions
  exactly decompose one-symbol residual derivatives.

- `residualTraceMachineOfStablePartition`
  Builds a residual trace machine from any stable observable quotient.

- `canonicalResidualTraceMachine`
  The residual trace machine associated to a residual trace quotient witness.

- `ResidualTraceMachineIsomorphism`
  An isomorphism between residual trace machines preserving both transition
  structure and residual languages.

- `sameRelationStablePartitionsInduceIsomorphicResidualMachines`
  Stable partitions with the same induced relation yield isomorphic residual
  machines.

- `residualWitnessesInduceIsomorphicResidualMachines`
  Canonical residual machines from residual quotient witnesses are unique up to
  isomorphism.

- `ResidualTraceMachineHomomorphism`
  A surjective structure-preserving map between residual trace machines that
  also preserves the represented residual language at each source state.

- `refinementInducesResidualTraceMachineHomomorphism`
  Any refinement from a coarser stable partition to a finer stable partition
  induces a collapse homomorphism from the finer residual machine to the
  coarser one.

- `TerminalResidualTraceMachine`
  A residual trace machine that every stable quotient residual machine factors
  through.

- `coarsestStablePartitionInducesTerminalResidualMachine`
  The residual machine of any coarsest stable partition is terminal among
  residual machines induced by stable quotients.

- `canonicalResidualTraceMachineFactor`
  Every stable quotient residual machine factors through the canonical residual
  machine attached to a residual trace quotient witness.

- `canonicalResidualTraceMachine_is_terminal`
  The canonical residual machine attached to a residual trace quotient witness
  is terminal among stable quotient residual machines.

- `realizedClassEnumeration`
  A deduplicated finite list enumerating the realized states of a quotient
  partition.

- `realizedClassCount`
  The number of realized quotient states induced by a partition.

- `stableResidualMachineStateCount`
  The state count of the residual machine induced by a stable partition.

- `residualTraceMachineHomomorphism_stateCount_le`
  Any surjective residual-machine homomorphism from a stable quotient machine to
  another forces the target state count to be at most the source state count.

- `coarsestStableResidualMachine_stateCount_minimal`
  The residual machine of a coarsest stable partition has no more states than
  any other stable quotient residual machine.

- `canonicalResidualTraceMachine_stateCount_minimal`
  The canonical residual machine attached to a residual trace quotient witness
  is minimal in state count among all stable quotient residual machines.

## Residual regex names

- `ResidualRegex`
  A small regex carrier for residual-language presentations.

- `RegexMatches`
  The trace semantics relation for residual regexes.

- `nullable`
  Tests whether a residual regex accepts the empty trace.

- `regexDerivative`
  The one-symbol Brzozowski derivative of a residual regex.

- `regexDerivativeTrace`
  Iterated derivative along a whole finite visible trace.

- `ResidualRegexPresentation`
  Assigns a residual regex expression to each residual-machine state.

- `regexPresentation_step_cover_exact`
  The one-step residual-machine successor cover matches the derivative of the
  presented regex exactly.

- `regexPresentation_accepts_iff_nullable_derivativeTrace`
  A recovered state accepts a trace exactly when the iterated derivative of its
  presented regex is nullable.

- `regexPresentations_trace_agree_iff_nullable_derivative_eq`
  Two presented residual states agree on a trace exactly when their derivative
  nullability results agree on that trace.

- `regexPresentations_trace_distinguishes_iff_nullable_derivative_ne`
  A trace distinguishes two presented residual states exactly when their
  derivative nullability results disagree.

- `ResidualRegexSeparatingWitness`
  A finite trace whose iterated derivatives separate two presented residual
  states by nullability.

- `recovered_distinguishing_trace_to_regex_separator`
  Converts a recovered distinguishing trace witness into a separating residual
  regex witness.

- `regex_separator_to_recovered_distinguishing_trace`
  Converts a separating residual regex witness back into a recovered
  distinguishing trace witness.

- `exists_recovered_distinguishing_trace_iff_exists_regex_separator`
  Recovered distinguishing traces exist exactly when separating regex witnesses
  exist.

- `effective_recovered_change_iff_exists_regex_separator`
  Effective recovered change is equivalent to existence of a separating regex
  witness.

- `derivativeSeparationAtDepth`
  Existence of a derivative-based separating trace of a fixed length.

- `MinimalRecoveredDistinguishingTraceWitness`
  A recovered distinguishing trace witness that is shortest in trace length.

- `minimal_recovered_distinguishing_trace_yields_minimal_derivative_depth`
  A shortest distinguishing trace induces a minimal derivative-depth separator.

## Obfuscation-aware diff names

- `noEffectiveGraphChange`
  Two observable-graph start states accept exactly the same finite visible
  trace language.

- `effectiveGraphChange`
  Graph-level effective change: the chosen start states are not trace
  equivalent.

- `GraphDistinguishingTraceWitness`
  A concrete finite visible trace accepted on one side and rejected on the
  other.

- `no_effective_graph_change_of_bisimulation`
  Any bisimulation between chosen start nodes rules out effective graph change.

- `effective_graph_change_iff_exists_distinguishing_trace`
  Graph-level effective change is equivalent to existence of a distinguishing
  trace witness.

- `noEffectiveRecoveredChange`
  Two residual-machine states carry exactly the same residual finite visible
  trace language.

- `effectiveRecoveredChange`
  Recovered-object effective change: the two residual states do not have the
  same language.

- `RecoveredDistinguishingTraceWitness`
  A finite visible trace that separates two residual-machine states.

- `no_effective_recovered_change_of_residual_machine_isomorphism`
  A residual-machine isomorphism preserves trace language at corresponding
  states.

- `effective_recovered_change_iff_exists_distinguishing_trace`
  Recovered-object effective change is equivalent to existence of a
  distinguishing trace witness.

- `no_effective_recovered_change_of_canonical_isomorphism`
  If two canonical residual machines are isomorphic, the matched states exhibit
  no effective semantic change.

- `quotientOfStablePartition`
  Turns a stable finite partition into an explicit observable graph quotient.

- `minimization_candidate_preserves_trace_if_stable`
  If the bounded refinement candidate is stable, then the induced quotient
  preserves the visible trace language.

## Applied VM toy

- `weakCandidate_not_stable`
  A coarse VM quotient that only tracks state role is not stable.

- `oneRoundCandidate_not_stable`
  One refinement round still fails to separate the two entry states.

- `twoRoundCandidate_sameRelation_practical`
  Two refinement rounds recover the same state relation as the practical VM
  quotient that tracks the latent branch summary.

- `practicalCandidate_preserves_jumpZero_trace`
  The practical quotient preserves the visible zero-branch trace.

- `practicalCandidate_preserves_fallthrough_trace`
  The practical quotient preserves the visible nonzero fallthrough trace.

## Dispatcher VM toy

- `oneRoundCandidate_entry_merge`
  After one refinement round, the two entry dispatch states are still merged.

- `twoRoundCandidate_not_stable`
  Even after two rounds, the dispatcher-flavored VM quotient is still not
  stable.

- `threeRoundCandidate_entry_split`
  Three refinement rounds finally separate the zero and nonzero entry states.

- `threeRoundCandidate_push_split`
  By the third round, the push handlers are also separated by the recovered
  latent branch information.

- `threeRoundCandidate_branch_split`
  The branch dispatcher states are distinguished in the recovered partition.

- `practicalCandidate_preserves_jump_trace`
  The dispatcher-flavored practical quotient preserves the jump-zero trace.

- `practicalCandidate_preserves_add_trace`
  The dispatcher-flavored practical quotient preserves the add trace.

## Weak dispatcher VM toy

- `weakDispatcherCongruence`
  A finite weak observational congruence for the tau-hidden dispatcher toy VM.

- `weakDispatcherProjectedObserve_eq`
  The projected weak observation of each concrete state is determined exactly by
  its practical quotient class.

- `finite_tau_labeled_congruence_implies_observable_recoverable weakDispatcherCongruence`
  The weak dispatcher quotient recovers the exact observable graph.

- `finite_tau_labeled_congruence_implies_trace_recoverable weakDispatcherCongruence`
  The same quotient also recovers the exact visible trace language.

## Dispatcher semantic projection

- `eraseDispatcherTrace`
  Erases dispatcher-only host actions from a VM trace.

- `dispatcherEdge_projects_to_semantic`
  Every concrete dispatcher edge is either internal noise at the semantic level
  or a genuine semantic edge.

- `vmGraphTrace_projects_to_semantic`
  Every host-level dispatcher trace projects to a trace in the compact semantic
  graph.

- `vmGraphAcceptsTrace_projects_to_semantic`
  Accepted host-level traces project to accepted semantic traces.

- `semanticClassOfPracticalClass`
  Collapses recovered practical quotient classes to the smaller semantic control
  classes.

- `practicalCandidateGraph_jump_trace_projects_to_semantic`
  The recovered practical quotient graph still projects the zero-branch host
  trace to the compact semantic jump trace.

- `practicalCandidateGraph_add_trace_projects_to_semantic`
  The recovered practical quotient graph still projects the nonzero host trace
  to the compact semantic add trace.

## Toy unpacker

- `eventual_quiescent_image`
  The finite unpacking prefix reaches the quiescent OEP state.

- `packedEdge_projects_to_payload`
  Each packed-host edge is either pure unpacking noise or a genuine payload
  edge after projection.

- `packedTrace_projects_to_payload`
  Every packed-host trace projects to a payload trace after erasing unpacking
  noise.

- `packedAcceptsTrace_projects_to_payload`
  Accepted packed-host traces project to accepted payload traces.

- `quiescent_payload_recoverable`
  Once execution is in the quiescent stage, accepted traces recover the payload
  semantics after unpacking noise is erased.

- `stagewise_recoverability_after_unpacking`
  Any accepted host trace with the unpacking prefix projects to a payload trace
  once the prefix noise is erased.

- `stagewise_branch_trace_exact`
  The packed-host branch trace with its unpacking prefix is accepted exactly
  when the payload branch trace is accepted.

- `stagewise_fallthrough_trace_exact`
  The packed-host fallthrough trace with its unpacking prefix is accepted
  exactly when the payload fallthrough trace is accepted.

## Graph-mutation unpacker

- `graphEdgeSubset`
  Inclusion between two revealed graphs at the level of observable edges.

- `writePayload_mutates_revealed_graph`
  The `writePayload` step monotonically extends the revealed graph from the
  sealed stage to the written stage.

- `writePayload_adds_payload_edges`
  Any payload edge is absent before `writePayload` and present immediately after
  it.

- `revealed_graph_stabilizes_at_quiescence`
  Once the payload has been written, the revealed graph does not change again at
  quiescence.

- `writePayload_revealed_graph_recovers_future_traces`
  After `writePayload`, the remaining host trace already projects to the
  revealed graph, even before the jump to OEP.

- `graph_mutation_stagewise_recoverability_after_unpacking`
  The full unpacking prefix recovers the final quiescent revealed graph.

## Toy unpacker detection

- `stepPacked_sound`
  Every successful detector step corresponds to a real packed-host graph edge.

- `runPackedTrace_sound`
  A successful detector replay yields a genuine packed-host graph trace.

- `firstQuiescentState_sound`
  Whenever the detector returns a state, that state is already in the quiescent
  image stage.

- `detectFirstQuiescent_at_oep`
  The first quiescent state reached by the unpacking prefix is exactly `oep`.

- `detectFirstQuiescent_branch_trace`
  Adding the branch payload trace after the unpacking prefix still detects the
  same OEP handoff point.

- `detectFirstQuiescent_fallthrough_trace`
  Adding the fallthrough payload trace after the unpacking prefix still detects
  the same OEP handoff point.

- `oep_detection_enables_payload_recovery`
  Once the detector finds OEP on a stagewise trace, payload recovery follows by
  the unpacking recovery theorem.

## Multi-stage unpacker

- `first_reveal_reaches_intermediate_oep`
  The first reveal prefix reaches an intermediate OEP.

- `first_reveal_not_yet_quiescent`
  The first OEP is not yet the final quiescent payload stage.

- `second_reveal_reaches_final_oep`
  A second reveal prefix takes the intermediate OEP to the final OEP.

- `eventual_final_quiescent_image`
  The combined reveal prefix reaches the final quiescent image.

- `multiPackedTrace_projects_to_payload`
  Every multi-stage host trace projects to the final payload trace after
  erasing reveal noise.

- `multistage_recoverability_after_full_reveal`
  Any accepted host trace with the full reveal prefix projects to an accepted
  final payload trace.

- `multistage_branch_trace_exact`
  The branch behavior is accepted by the host graph exactly when it is accepted
  by the final payload graph after the full reveal prefix.

- `multistage_fallthrough_trace_exact`
  The fallthrough behavior is accepted by the host graph exactly when it is
  accepted by the final payload graph after the full reveal prefix.

## Multi-stage unpacker detection

- `stepMultiPacked_sound`
  Every successful detector step corresponds to a real multi-stage host edge.

- `runMultiPackedTrace_sound`
  A successful detector replay yields a genuine multi-stage host trace.

- `firstFinalQuiescentState_sound`
  Whenever the detector returns a state, that state is already in the final
  quiescent stage.

- `detectFirstFinalQuiescent_after_first_reveal`
  The detector deliberately returns `none` after the first reveal prefix.

- `intermediate_oep_detection_is_not_enough`
  The first OEP landing point is not yet sufficient for final payload
  recovery.

- `detectFirstFinalQuiescent_at_final_oep`
  The detector returns `some finalOEP` exactly after the full reveal prefix.

- `detectFirstFinalQuiescent_branch_trace`
  Appending the branch payload trace still detects the same final OEP handoff
  point.

- `detectFirstFinalQuiescent_fallthrough_trace`
  Appending the fallthrough payload trace still detects the same final OEP
  handoff point.

- `final_oep_detection_enables_payload_recovery`
  Once the detector finds the final OEP on a stagewise trace, final payload
  recovery follows.

## Multi-stage dump certification

- `revealStableFrom`
  A state is reveal-stable when every accepted continuation is already
  reveal-free.

- `certifiedDumpPoint`
  A certified dump point is both quiescent and reveal-stable.

- `quiescent_graphTrace_is_reveal_free`
  Any trace that starts from a quiescent state is reveal-free.

- `stage1OEP_is_not_reveal_stable`
  The intermediate OEP still admits future reveal-only transitions.

- `stage1OEP_is_not_certified_dump_point`
  The intermediate OEP is not yet a justified dump point.

- `finalOEP_is_certified_dump_point`
  The final OEP is a certified dump point.

- `detected_state_is_certified_dump_point`
  Any state returned by the final-quiescence detector is certified.
