# Overview

`ObfuscationMath` models a program as a deterministic small-step machine with a
finite block carrier and a finite abstract control carrier.

The practical companion documents are:

- `docs/practical_pipeline.md`
- `docs/failure_triage.md`
- `docs/semantic_diff.md`

The central construction is the abstract control state:

- concrete state `s`
- block projection `block s`
- abstraction map `alpha s`
- combined control state `(block s, alpha s)`

The key design choice is to require a **control-faithful abstraction**:
whenever two concrete states have the same abstract control state, their
one-step successors project to the same abstract control successor.

This lets us recover the abstract CFG by inspecting one representative concrete
state per abstract control state.

## Quotient generalization

The project now also exposes a more canonical quotient view. Instead of starting
from a function into `(block, abstract-state)`, we can start from a finite
control congruence:

- a finite quotient carrier of concrete states
- one quotient class per control-equivalent family
- same-class states agree on block identity
- same-class states have the same successor quotient class

This turns the abstraction theorem into a quotient theorem:

- abstraction level: recoverability from a control-faithful classifier
- congruence level: recoverability from a finite-index control congruence

The abstraction theorem is then a corollary of the congruence theorem via the
induced quotient map `s ↦ (block s, alpha s)`.

## Existence theorem

The project now also states the control story as a genuine equivalence, not
just a sufficient condition.

Instead of starting from representatives and a recovery algorithm, it introduces
`FiniteControlQuotientWitness`, which contains only:

- a finite class map `classOf`
- a class-level block map `blockOf`
- a class-level next-step map `next`
- exactness equations saying these two class-level maps already capture the
  concrete machine

The new flagship theorem is:

- `exact_cfg_recoverable_iff_finite_control_quotient_exists`

In words:

- exact finite CFG recoverability implies existence of a finite control
  quotient
- existence of a finite control quotient implies exact finite CFG recoverability

This is the first place where the project stops saying merely "a good quotient
is enough" and starts saying "a good quotient is exactly what recoverability
is."

The same pattern now also holds at the observational level.

Instead of starting from an observational congruence plus representatives, the
project introduces `FiniteObservationalQuotientWitness`, which contains only:

- a finite observational class map
- a class-level anchor map
- a class-level visible successor relation
- exactness conditions saying these class-level objects already capture the
  observable behavior of the machine

This yields the second flagship equivalence:

- `exact_observable_recoverable_iff_finite_observational_quotient_exists`

So both the control and observational stories now have the same shape:
recoverability is characterized by the existence of the right finite quotient.

## What is recovered

The recovered graph is the reachable abstract control graph:

- nodes are abstract control states
- edges are abstract successors induced by concrete one-step execution
- reachability is computed by a bounded finite worklist closure

## What is not claimed

The project does **not** claim that a finite number of deterministic blocks is
enough to recover the CFG. That weaker statement fails once control depends on
unbounded hidden data.

## First specialization

The foundational theorem is abstraction-generic. The toy `VPCMini` example then
shows how a VPC-sensitive abstraction fits the framework without making VPC the
definition of obfuscation itself.

## Observational quotient layer

The project now also includes an observational layer that separates control
recovery from visible-semantics recovery.

Instead of asking only whether the next control state is recoverable, this
layer asks whether the program admits a finite quotient of visible behavior
after internal interpreter noise, junk updates, or opaque-predicate
scaffolding has already been hidden.

This is modeled by an `ObservationMachine`:

- `observe s` is the visible behavior that remains after internal mechanics are
  hidden
- `anchor s` records the observational region or phase of the machine
- a finite observational congruence groups states with the same visible
  successor classes

The toy `OpaquePredicateToy` example shows the observational analog of the
control theorem: junk structure is already hidden, and the recovered object is
the visible quotient graph rather than the raw internal control graph.

## Weak observation layer

The project now also includes a weak-observation layer for the common setting
where visible behavior is not given directly, but must be derived from a
`tau`-labeled small-step semantics.

This is modeled by a `WeakStepMachine`:

- `step s` returns `tau` or visible labeled successors
- `tauClosure` computes bounded `tau*` reachability over the finite state
  carrier
- `weakObserve s` computes `tau* ; visible ; tau*`
- `toObservationMachine` turns that derived weak behavior into the existing
  observational interface

This layer also gives a direct reading of control-flow flattening. If
dispatcher plumbing is modeled as `tau` and the remaining visible labels are
the semantic block transitions we care about, then a finite weak observational
congruence is exactly a finite dispatcher-faithful quotient. The project names
this corollary explicitly in
`ObfuscationMath.Theorems.FlatteningRecoverability`:

- `finite_dispatcher_faithful_quotient_implies_flattened_cfg_recoverable`
- `finite_dispatcher_faithful_quotient_implies_flattened_trace_recoverable`

So flattening fits the framework as a special case of weak observational
recoverability rather than as a separate theory.

This keeps the recovery theorem modular. The mathematics of recoverability does
not change; only the way visible behavior is obtained becomes more realistic.

## Handler-level VM layer

The project now also makes explicit the modeling move needed for VM-based
obfuscation such as VMProtect or Themida VM mode.

The problem is that a host-level CFG may have only one giant dispatcher block,
so basic-block recovery can collapse all VM handlers into one node. To avoid
that, `ObfuscationMath.Core.HandlerMachine` separates:

- concrete interpreter states
- the current VM handler selected by those states
- the deterministic next interpreter state

`ObfuscationMath.Theorems.VMHandlerRecoverability` then restates the existing
recoverability theorem at that handler level:

- `HandlerAbstraction`
- `finite_handler_control_faithful_abstraction_implies_handler_cfg_recoverable`

So the target CFG is no longer "host basic blocks" but "VM handlers plus finite
virtual-state summary."

The toy file `ObfuscationMath.Applied.VM.HandlerLevelLTS` shows the intended
contrast directly:

- the host basic-block graph has only `dispatchLoop -> dispatchLoop` and
  `dispatchLoop -> halt`
- the handler-level CFG distinguishes
  `pushLit(zero) -> jumpZero`,
  `pushLit(nonzero) -> add`,
  and the separate exits to `halt`

This is the right modeling layer for virtualization obfuscation: handler
identity must be part of the recovered control state, even when all host code
physically sits inside one dispatcher loop.

## Inter-procedural quotient layer

The project now also makes explicit the modeling move needed when the recovery
target is not a single function but a whole call graph.

The problem is that an intra-procedural view can collapse a callee to one
visible action. Once a caller enters `B`, the internal points of `B` and the
return target back into `A` disappear behind one summary edge. To avoid that,
`ObfuscationMath.Core.InterproceduralMachine` separates:

- concrete execution states
- the current global program point
- the concrete call stack

`ObfuscationMath.Theorems.InterproceduralRecoverability` then restates the
recoverability theorem for quotients whose abstract state carries a finite
call-context summary:

- `InterproceduralAbstraction`
- `finite_call_context_faithful_abstraction_implies_global_cfg_recoverable`

So the recovered object is no longer a per-function CFG but a global quotient
over:

- current program point
- finite call-context summary

The toy file `ObfuscationMath.Examples.InterproceduralQuotientToy` shows the
intended contrast directly. The same callee `B` is called from two call sites in
`A`.

- if we keep only the current point, `bExit` does not determine its successor
- if we keep `current point + call context`, the recovered graph distinguishes
  the left and right return edges exactly

This is the right modeling layer for inter-procedural recovery: once returns are
context-sensitive, the call-context summary is part of the recovered control
state, not an implementation detail to hide behind one visible action.

## Observation-function justification

The project now also makes explicit what it means to justify the choice of
which low-level steps count as internal `tau` noise and which count as visible
semantic actions.

This is packaged in `ObfuscationMath.Core.ObservationClassifier` through the
structure `ObservationPolicy`. A classifier is accepted only when it satisfies
three conditions:

- `tau` closure preserves the semantic projection
- every classified visible edge projects to a semantic edge
- every semantic edge is realized by some `tau* ; visible ; tau*` pattern

The theorem
`ObfuscationMath.Theorems.ObservationFunctionJustification.observation_function_justified_by_policy`
then says that the extracted observation function is exact: membership in the
derived observation relation is equivalent to membership in the semantic graph.

The project now also exposes the practical bridge from local edge rules to that
global policy. `ObfuscationMath.Core.ObservationClassifier` introduces:

- `tau_closure_preserves_projection_of_tau_step_stutter`
- `LocalObservationPolicyBuilder`
- `LocalObservationPolicyBuilder.toObservationPolicy`

The intended reading is:

- prove locally that every classified `tau` step is semantic stutter
- prove locally that every classified visible step projects to the right
  semantic edge
- supply the usual semantic-edge realization witness
- then assemble those local facts into a global `ObservationPolicy`

The user-facing wrapper
`observation_function_justified_by_local_rules`
then gives the same exactness statement directly from that local builder.

At the applied VM layer, the dispatcher example now exposes the engineering
criterion directly:

- `dispatcher_tau_edge_is_semantic_stutter`
- `dispatcher_visible_edge_projects_exactly`

So the decision to mark `loadHandler` or `dispatch` as internal noise is no
longer just an intuition. It is justified by proving that those edges are
semantic stutter, while the remaining classified-visible edges project exactly
to payload semantics.

The project now also states the two main failure modes explicitly. In
`ObfuscationMath.Theorems.ObservationPolicySoundness`:

- `visible_as_tau_overmerge_witness_blocks_sound_local_policy`
  says that if a classifier hides a real semantic change as `tau`, then no
  sound local observation policy can exist
- `tau_as_visible_undermerge_witness_blocks_sound_policy_for_graph`
  says that if a classifier exposes a pure internal step as visible, then no
  sound policy can exist for the intended semantic graph

The toy file `ObfuscationMath.Examples.ObservationPolicySoundnessToy` packages
both:

- an API-resolve failure that hides a semantic phase change as `tau`
- an internal helper edge that is spuriously marked visible

So the framework now tells us both how to justify an observation policy when it
is right and how to refute one when the classifier is wrong.

## KAT rewrite layer

The project now also includes a lightweight Kleene-algebra-with-tests layer for
rewrite correctness.

This lives in `ObfuscationMath.Core.KAT`, which introduces:

- `KatExpr` for `zero`, `one`, tests, atoms, union, sequencing, and star
- `KatModel` for interpreting tests as state predicates and atoms as binary
  relations
- `KatHolds` as the path semantics of a KAT expression

The main deobfuscation use is not to re-prove quotient recoverability, but to
say that a rewrite from a host-side path expression to a semantic path
expression is correct.

That bridge is now formalized in
`ObfuscationMath.Theorems.KATRewriteCorrectness`:

- `projectedObservationKATModel` interprets an action atom by the already
  derived weak observation relation
- `semanticProjectionKATModel` interprets the same atom by the semantic graph
- `projected_observation_atom_exact` says these two interpretations agree
  pointwise under an `ObservationPolicy`
- `projected_observation_kat_exact` lifts that pointwise agreement to all KAT
  expressions
- `guarded_observation_rewrite_exact` packages the common rewrite pattern
  `test q ; atom a ; test q'`

So the observation layer now has two equivalent readings:

- quotient style: `tau* ; visible ; tau*` is the right recovered edge relation
- KAT style: guarded host-side path expressions can be rewritten to guarded
  semantic path expressions without changing meaning

The toy file `ObfuscationMath.Examples.WeakDispatcherKATToy` gives the first
concrete witness that dispatcher-style overhead-collapsed observation and its
semantic path expression agree on guarded steps.

## Transduction layer

The project now also includes a transduction reading of protected execution.

Instead of viewing packing, flattening, and virtualization only as three
recovery theorems glued together after the fact, this layer treats each
protection-removal step as a deterministic trace transducer:

- `DeterministicTransducer` is a stateful trace transformer
- `run` interprets a whole input trace
- `compose` composes two protection layers as transducers
- `run_compose` proves that running the composed transducer is the same as
  running the first and then the second

On top of this, `ObfuscationMath.Theorems.TransductionComposition` packages a
recoverability theorem directly around transducers:

- `TransductionProtectionLayer` is a protection-removal layer whose trace map is
  realized by a deterministic transducer
- `composeTransductionProtectionLayers` composes such layers
- `compose_exact_transduction_layers` and
  `three_stage_exact_transduction_recovery` lift exactness through transducer
  composition

This matters conceptually because it shifts the reading of layered protectors:

- earlier layer: exact recovery stages compose
- new layer: the protector itself is a composed trace transformer, and exact
  recovery follows from the exactness of the component transductions

The file `ObfuscationMath.Examples.LayeredProtectionTransductionToy` gives the
first witness of this style. Packing erasure, dispatcher erasure, and virtual
summary are each implemented as explicit deterministic transducers, and their
composition recovers the same canonical branch traces as the earlier
stage-theoretic toy.

## Impossibility layer

The project now also includes a negative counterpart to the recoverability
results in `ObfuscationMath.Theorems.ImpossibilityCharacterization`.

The guiding idea is simple: if a program contains arbitrarily large families of
states that are pairwise distinguishable by any quotient-invariant signature,
then no finite quotient can exist.

The file formalizes this in two ways:

- `no_finite_control_quotient_of_unbounded_control_signature_family`
- `no_finite_observational_quotient_of_unbounded_observation_support_family`

The second theorem is especially relevant for practical obfuscation. It says
that if we can build arbitrarily large state families whose visible
anchor-projected observation support is pairwise different, then there is no
finite observational quotient and therefore no exact finite recovery target.

The example
`ObfuscationMath.Examples.DataDependentDispatchImpossible`
packages the concrete engineering intuition. Every dispatcher state has the same
current anchor, but emits a visible label carrying a different payload-dependent
dispatch value. This yields an unbounded observation-support family, so the toy
data-dependent dispatcher admits no finite observational quotient at all.

The project now also exposes the same failure mode for externalized control in
`ObfuscationMath.Core.OracleObservation` and
`ObfuscationMath.Theorems.OracleImpossibility`.

Instead of pretending that all control-relevant state is internal, this layer
models an extended state `(local control, oracle value)` where the oracle may
stand for a server-provided key, a hardware register, or another environment
parameter.

The new criterion is:

- if a fixed local control anchor admits arbitrarily large oracle families that
  are pairwise distinguishable under observational support
- then no finite observational quotient exists for the extended machine

This is exactly the shape needed for two practically important negative stories:

- `ObfuscationMath.Examples.ServerKeyDispatchImpossible`
- `ObfuscationMath.Examples.HardwareOracleDispatchImpossible`

In both cases the local dispatcher anchor stays fixed, but the oracle keeps
injecting fresh control-relevant information into the visible support. So the
reason recoverability fails is no longer "the CFG is complicated." It is that
the relevant quotient carrier is forced to grow without bound.

## Composition layer

The project now also includes an explicit composition layer in
`ObfuscationMath.Theorems.CompositionRecoverability`.

This closes a practical gap for layered protectors such as unpacking plus
flattening plus virtualization. Instead of treating each recovery theorem in
isolation, the new interface packages a stage by:

- an admissible trace language
- a source acceptance predicate
- a target acceptance predicate
- a trace translation map
- a soundness theorem from accepted source traces to accepted translated traces

On top of that interface the project proves:

- `compose_trace_recovery_stages`
- `compose_exact_trace_recovery_stages`
- `three_stage_exact_trace_recovery`
- `graphTraceRecoveryStage`

So an `unpack -> de-flatten -> de-virtualize` pipeline can now be expressed as
three composable stages rather than three unrelated lemmas.

The file `ObfuscationMath.Examples.LayeredProtectionCompositionToy` provides a
small witness of this idea: a protected trace alphabet, a flattened trace
alphabet, a semantic VM trace alphabet, and a final canonical trace alphabet
are linked by three exact recovery stages, and the end-to-end theorem is
obtained by `three_stage_exact_trace_recovery`.

The file `ObfuscationMath.Examples.ModuleBackedCompositionToy` then pushes this
one step closer to practice. Instead of synthetic alphabets at every layer, it
builds a packed wrapper around the existing `vmGraph`, reuses the actual
`practicalCandidateGraph` quotient theorem, and finishes with the real
dispatcher-to-semantic projection theorem. The resulting end-to-end witness is
still tiny, but it now factors through the same applied modules used elsewhere
in the project.

The file `ObfuscationMath.Examples.MultiStageModuleBackedCompositionToy` then
adds a second reveal stage in front of that same module-backed pipeline. This
is the first witness in the project that reads like a Themida-style story:

- staged reveal to a final quiescent OEP
- handoff into a protected VM payload
- exact recovery through the stable practical quotient
- final projection into the semantic dispatcher-erased graph

The file `ObfuscationMath.Examples.MultiStageModuleBackedDetectionToy` adds the
next practical layer on top of that witness:

- executable first-final-dump detection
- a certified dump-point predicate
- a proof that intermediate landings are not certified
- a proof that final detected dump points enable the downstream semantic
  recovery theorem

## Trace layer

The project now also proves that recoverability is not limited to one-step
visible edges.

Once the recovered observable graph is exact at the edge level, it is also
exact for finite visible traces:

- `graphTrace` describes traces in the recovered quotient graph
- `semanticTrace` describes traces in the semantic observable transition system
- the trace theorem shows these coincide exactly

This upgrades the interpretation of the project from "we recover the next
visible step" to "we recover the finite visible trace language of the quotient
model."

## Coinductive trace layer

The project now also includes a first infinite-state generalization of the
trace semantics. The finite minimization and quotient theorems still target
finite recovered objects, but the trace language itself is no longer confined
to finite carriers.

This is modeled in three pieces:

- `CoTrace alpha := Nat -> alpha` as an infinite visible stream
- `ObservableSystem`, which replaces finite graph enumeration by an arbitrary
  observable step relation
- `systemAcceptsCoTracePrefixes`, which interprets an infinite trace by asking
  whether all of its finite prefixes are realizable

The resulting theorems in
`ObfuscationMath.Theorems.ObservableSystemCoinductive` say:

- bisimulation preserves finite traces even for arbitrary observable systems
- finite trace equivalence implies equality of all coinductive prefix languages
- therefore bisimilar states have the same accepted finite prefixes of every
  infinite visible stream

This is the right first extension beyond the finite-carrier setting. It avoids
overclaiming a fully coinductive quotient minimization theory for infinite
state spaces, but it already captures the key semantic message: if two states
are bisimilar, no infinite visible behavior can separate them by any finite
prefix observation.

## Bisimulation layer

The project now also includes an observable bisimulation layer between finite
observable graphs.

This is the right precursor to minimization:

- a bisimulation relation says two quotient graphs simulate each other's
  visible steps exactly
- the bisimulation theorem then shows that related nodes have the same finite
  visible trace language

In other words, trace-preserving minimization can now be phrased as
"merge only states that are bisimilar."

## Quotient minimization layer

The project now also turns that slogan into an explicit construction.

Given a finite observable graph and a finite class map whose projected outgoing
visible behavior is class-faithful, the project constructs:

- `quotientGraph`, a finite merged observable graph on quotient classes
- `quotientRelation`, the canonical map from original states to quotient classes

The main theorem then shows that this quotient relation is an observable
bisimulation, so the quotient graph preserves the visible trace language of the
original graph.

## Algorithmic minimization layer

The project now also includes a first algorithmic minimization layer on top of
the quotient theory.

For a finite observable graph with an explicit node list, it defines:

- `oneClassPartition`, the coarsest starting partition
- `refinePartition`, which splits states by their current projected visible
  successor signatures
- `iterateRefinement`, a bounded refinement loop
- `minimizationCandidate`, the partition obtained after iterating refinement for
  the size of the node carrier

The current correctness theorem is intentionally modular:

- if the resulting candidate partition is stable, then it yields a quotient
  graph
- that quotient graph preserves the finite visible trace language

This keeps the algorithmic layer practical without overclaiming a global
coarsest-fixpoint theorem before the proof infrastructure is ready.

The project now also proves the fixed-point behavior of this refinement loop:

- `refinePartition` is monotone in the expected direction and only splits
  classes
- stability is exactly the statement that one more refinement step does not
  change the induced partition relation
- once a partition is stable, any further bounded refinement iterations keep
  the same partition relation

So the current algorithmic story is already stronger than "run refinement for a
bounded amount of fuel." It also says that the mathematical content of the
partition stops changing as soon as stability is reached.

The project now also adds a feature-basis completion theorem for this
algorithmic layer. The file
`ObfuscationMath.Theorems.ObservableFeatureBasisCompletion` formalizes the
practical case where we do not start from the one-class partition, but from a
hand-designed feature partition.

The key definition is:

- `FeatureBasisSufficient target basis`

Its intended reading is not that the basis already matches the true quotient,
but that the true quotient can be obtained by further splitting the basis. In
other words, the basis does not impose distinctions that the target quotient
would later need to merge away.

Under that assumption, the new theorems show:

- if the target quotient is coarsest stable and some iterate from the basis is
  stable, then that iterate has the same partition relation as the target
- a stable iterate always appears within the existing pair-count bound
- therefore a sufficient basis reaches the true target quotient within the same
  quadratic round budget already proved for the naive refinement loop

This is the first explicitly practical completeness theorem for the current
refinement engine: if the chosen features are expressive enough in the right
direction, bounded refinement does not merely stabilize, it stabilizes at the
intended quotient.

The project now also adds a first honest complexity statement for this current
refinement loop. In
`ObfuscationMath.Theorems.ObservableMinimizationComplexity`, the measure
`sameClassPairCount` counts how many ordered node pairs still lie in the same
partition class. The new proof shows:

- every unstable refinement step strictly decreases that measure
- the measure is bounded by `nodes.length * nodes.length`
- therefore, starting from `oneClassPartition`, stability is reached within
  quadratic many rounds

This is intentionally a round bound for the current whole-partition
recomputation algorithm. It is not yet an `O(n log n)` time theorem. Reaching
that would require a different algorithmic layer, closer to a worklist or
Hopcroft-style splitter algorithm, rather than the present direct
`iterateRefinement` definition.

That next layer is now also present in abstract form. The files
`ObfuscationMath.Core.ObservableHopcroftMinimization` and
`ObfuscationMath.Theorems.ObservableHopcroftComplexity` do not yet implement a
full executable Hopcroft worklist, but they formalize its core charging
argument:

- `SmallerHalfChargeTrace` records the sequence of class sizes seen by one edge
  or state whenever it is reprocessed
- the invariant is that every reprocessing event moves to a class of size at
  most half the previous one
- `smaller_half_trace_length_le_log_budget` proves that any one such charge
  trace has length at most `log2 n + 1`
- `hopcroft_total_charge_cost_le_edgeCount_mul_log_stateCount` then lifts this
  to a global `O(m log n)`-shaped budget for `m` tracked edge-charge traces

So the codebase now distinguishes two different complexity stories cleanly:

- `ObservableMinimizationComplexity`: quadratic bound for the current naive
  global recomputation loop
- `ObservableHopcroftComplexity`: logarithmic per-edge charging bound for an
  abstract smaller-half worklist discipline

The project now also proves the first coarseness theorem for this algorithmic
layer:

- every stable partition refines the bounded minimization candidate
- therefore, if the candidate itself is stable, it is the coarsest stable
  partition
- any two coarsest stable partitions induce the same partition relation

So the project now has the beginnings of a canonical minimization story. It is
not yet phrased as a full graph-isomorphism theorem, but it already shows that
the stable quotient is unique at the level of the induced state equivalence.

The project now also adds the first explicit trace-quotient theorem:

- same-class states in a stable partition are trace-equivalent
- if a stable partition also identifies every trace-equivalent pair, then it is
  the coarsest stable partition
- any two such trace-quotient partitions induce the same partition relation

This is the first genuinely Myhill-Nerode-like statement in the project. It
connects the algorithmic partition machinery to the semantic object we really
care about: the finite visible trace language.

The project now also upgrades that uniqueness statement from relations to
graphs:

- stable partitions with the same induced concrete-state relation yield
  isomorphic realized quotient graphs
- therefore any two trace-quotient partitions yield isomorphic realized
  quotient graphs

So the current theory now reaches "canonical quotient up to isomorphism" at the
realized observable graph level.

The project now also strengthens this from uniqueness to minimality:

- whenever `p` is a coarsest stable partition and `q` is any stable partition,
  the realized quotient graph of `q` factors onto the realized quotient graph of
  `p`
- the factor map is surjective and edge-preserving
- therefore, if `minimizationCandidate` is stable, every stable quotient graph
  collapses onto it

This is stronger than saying merely that the minimal quotient is unique. It
says the minimal quotient is the universal target of every stable quotient in
the current finite observable setting.

The project now packages that statement explicitly as a universal property:

- `TerminalStableQuotient` says a stable quotient receives a surjective
  edge-preserving factor map from every other stable quotient
- every coarsest stable partition is terminal in this sense
- every trace quotient is terminal as a corollary
- if `minimizationCandidate` is stable, it is terminal as well

So the current theory does not merely identify a minimal quotient. It presents
that quotient as the canonical terminal object among all stable finite
observable quotients.

The project now also packages the trace-equivalence side explicitly:

- `TraceQuotientUniversalWitness` consists of a finite partition together with
  exact class equality for finite visible trace equivalence and the terminal
  stable quotient property
- `finiteTraceEquivalenceQuotientExists` states existence of such a witness
- `finite_trace_equivalence_quotient_exists_iff_trace_quotient_partition_exists`
  shows this is exactly the same as existence of a trace quotient partition
- any two such witnesses yield isomorphic realized quotient graphs

This is the cleanest current Myhill-Nerode-style packaging in the project: a
finite trace quotient exists exactly when the finite trace semantics can be
captured by a terminal stable observable quotient.

The project now also makes that reading more direct by introducing residual
trace languages:

- `residualTraceLanguage g s` is the finite visible trace language accepted from
  state `s`
- `stateTraceEquivalent` is proved equivalent to equality of residual trace
  languages
- `ResidualTraceQuotientUniversalWitness` packages a finite partition that is
  exact for residual-language equality and terminal among stable quotients

So the project can now say the Myhill-Nerode-style message in the most direct
form currently available in this codebase: the canonical quotient is a finite
quotient of residual trace languages.

The project now also connects those residual languages back to the observable
quotient graph:

- `classResidualTraceLanguage` interprets each realized quotient class as a
  residual trace language
- `residualDerivative` takes the one-symbol derivative of a residual language
- `class_residual_derivative_exact` proves that the derivative of a class
  language is exactly covered by the outgoing quotient-graph successors for that
  symbol

So the quotient graph is no longer just a finite partition artifact. It now
acts as a finite decomposition of residual-language derivatives.

The project now packages that reading as an explicit machine object:

- `ResidualTraceMachine` is a finite-state style machine whose states carry
  residual trace languages and whose transition relation exactly decomposes
  one-symbol derivatives
- `residualTraceMachineOfStablePartition` builds this machine from any stable
  quotient
- `canonicalResidualTraceMachine` specializes it to a residual trace quotient
  witness
- `residualWitnessesInduceIsomorphicResidualMachines` shows that canonical
  residual machines are unique up to isomorphism

The project now also adds the universal property for that machine:

- `ResidualTraceMachineHomomorphism` is a surjective structure-preserving map
  between residual machines that also preserves residual-language semantics
- `refinementInducesResidualTraceMachineHomomorphism` collapses any finer stable
  residual machine onto a coarser one along a refinement
- `TerminalResidualTraceMachine` packages the statement that every stable
  quotient residual machine factors through a given target machine
- `canonicalResidualTraceMachine_is_terminal` proves that the canonical
  residual machine attached to a residual quotient witness is terminal
- `canonicalResidualTraceMachineFactor` gives the explicit factor map from any
  stable quotient residual machine to that canonical target

So the canonical recovered object is now not only a quotient graph and not only
an abstract witness. It is also a canonical finite residual-language machine
with a direct universal property.

The project now also turns that universal property into an explicit minimality
statement:

- `realizedClassEnumeration` and `realizedClassCount` give a concrete finite
  state count for any realized stable quotient
- `residualTraceMachineHomomorphism_stateCount_le` proves that a surjective
  factor map can only collapse state count, never increase it
- `coarsestStableResidualMachine_stateCount_minimal` says every coarsest stable
  quotient machine is minimal in state count among stable quotients
- `canonicalResidualTraceMachine_stateCount_minimal` specializes this to the
  canonical residual machine built from a residual trace quotient witness

So the current endpoint is stronger again: the canonical residual machine is
not only unique and terminal, but also minimal in the precise finite-state
sense relevant to this development.

The project now also adds a regular-expression bridge on top of this residual
machine layer:

- `ResidualRegex` is a small regex carrier with `empty`, `epsilon`, `atom`,
  `plus`, `seq`, and `star`
- `regexDerivative` and `regexDerivativeTrace` provide one-symbol and whole-word
  derivatives
- `ResidualRegexPresentation` lets us attach a regex expression to each
  residual-machine state
- `regexPresentation_step_cover_exact` says one-step residual-machine successor
  cover is exactly the derivative of the source expression
- `regexPresentation_accepts_iff_nullable_derivativeTrace` turns membership in a
  recovered state language into a nullability check after derivative iteration
- `regexPresentations_trace_agree_iff_nullable_derivative_eq` and
  `regexPresentations_trace_distinguishes_iff_nullable_derivative_ne` connect
  semantic diff questions directly to derivative disagreement
- `ResidualRegexSeparatingWitness` packages a finite trace whose iterated
  derivatives make one presented state nullable and the other non-nullable
- `effective_recovered_change_iff_exists_regex_separator` turns recovered
  semantic change directly into existence of such a separating regex witness
- `minimal_recovered_distinguishing_trace_yields_minimal_derivative_depth`
  says a shortest distinguishing trace is already minimal as a derivative-depth
  separator

This lets the recovered quotient be read not only as a canonical residual
machine, but also as a derivative-driven regex-style semantic object.

## Obfuscation-aware diff layer

The project now also packages a first mathematical answer to the reverse-
engineering question: when two protected binaries differ syntactically, which
differences are actually effective after recovery?

The key move is to compare recovered observable objects rather than raw
protected code.

At the graph layer:

- `noEffectiveGraphChange` means two chosen start states accept exactly the same
  finite visible trace language
- `effectiveGraphChange` is the negation of that equivalence
- `GraphDistinguishingTraceWitness` packages a concrete finite trace accepted on
  one side and rejected on the other
- `effective_graph_change_iff_exists_distinguishing_trace` proves that such a
  witness exists exactly when the graph-level change is semantically effective

At the recovered-object layer:

- `noEffectiveRecoveredChange` compares residual-machine states by exact
  language equality
- `effectiveRecoveredChange` is the negation of that equality
- `RecoveredDistinguishingTraceWitness` packages the finite trace witness
- `effective_recovered_change_iff_exists_distinguishing_trace` proves that a
  recovered semantic change is equivalent to existence of such a witness

This also gives a clean invariance statement:

- if recovered objects are matched by a residual-machine isomorphism, then
  there is no effective change at the corresponding states
- in particular, `no_effective_recovered_change_of_canonical_isomorphism`
  applies this directly to canonical residual machines

So the framework can now answer a sharper question than "what bytes changed?".
It can ask: "which finite visible behaviors changed after unpacking,
de-flattening, de-virtualization, and quotient recovery?"

## Applied VM toy

The project now also includes a small applied VM-style example in
`ObfuscationMath.Applied.VM.PracticalQuotient`.

The point of this example is practical rather than purely structural:

- a weak quotient candidate that only tracks the coarse state role is too coarse
- one refinement round is still not enough, because the entry states still look
  identical while their branch targets are merged
- two refinement rounds recover the same concrete-state relation as the
  practical quotient that tracks the latent branch summary
- clean versus dirty entry noise is ignored on purpose, so the quotient keeps
  the control-relevant latent branch bit and discards irrelevant noise

This is the current bridge from the abstract quotient theory back to an
engineering reading of VM deobfuscation: choose a candidate control quotient,
refine it when projected successors disagree, and stop when the recovered
partition becomes stable.

The project now also includes a more realistic dispatcher-flavored variant in
`ObfuscationMath.Applied.VM.DispatcherPracticalQuotient`.

That example adds one more layer of indirection:

- entry dispatch states first select a push handler
- push handlers then route to branch dispatch states
- only after that do the branch-specific handlers diverge

The mathematical point is practical and useful:

- one refinement round is enough to expose the branch-dispatch split
- two rounds expose the push-handler split
- only three rounds expose the entry-state split

So the refinement depth now tracks hidden control depth. This is much closer to
how VM-based deobfuscation feels in practice: latent branch information often
needs to percolate backward through several dispatcher or handler layers before
the right quotient becomes visible.

The project now also includes a weak-observation version of that story in
`ObfuscationMath.Applied.VM.WeakDispatcherQuotient`.

That example hides the entry-dispatch step as `tau`, derives the weak
observation function `tau* ; visible ; tau*`, and then proves that the quotient
classes already line up with the practical control states:

- `entryZeroClean`, `entryZeroDirty`, and `pushZeroHandler` all collapse to the
  same projected visible behavior
- `entryNonzeroClean`, `entryNonzeroDirty`, and `pushNonzeroHandler` do the same
  on the nonzero side
- the recovered observable graph still exposes the two meaningful traces
  `[pushLit, jumpZero]` and `[pushLit, add]`

This is the current practical bridge between the weak-observation theory and
the VM examples: hidden dispatcher plumbing can be modeled as internal `tau`
steps without changing the control quotient that matters for deobfuscation.

The project now also adds an explicit semantic-projection layer in
`ObfuscationMath.Applied.VM.DispatcherSemanticProjection`.

This layer is intentionally engineering-facing:

- `loadHandler` and `dispatch` are treated as dispatcher noise and erased
- `pushLit`, `jumpZero`, and `add` survive as semantic labels
- `vmGraphTrace_projects_to_semantic` proves that every host-level dispatcher
  trace projects to a trace in a small semantic graph

So we can now say something stronger than "the quotient is stable." We can say
that the noisy host-level VM execution already factors through a compact
semantic graph once dispatcher plumbing is classified as internal noise.

The same file also now lifts that projection through the recovered practical
quotient graph itself:

- `semanticClassOfPracticalClass` collapses practical quotient classes to the
  smaller semantic control classes
- `practicalCandidateGraph_jump_trace_projects_to_semantic` and
  `practicalCandidateGraph_add_trace_projects_to_semantic` show that accepted
  traces in the recovered practical graph still project to the same compact
  semantic traces

So the practical quotient is no longer just a stable partition artifact. It can
be read as a concrete intermediate recovery object that still factors into a
smaller semantic deobfuscation target.

## Toy unpacker

The project now also includes a first unpacking-style example in
`ObfuscationMath.Applied.Packing.ToyUnpacker`.

This example is intentionally small, but it introduces the right staging idea:

- the packed host graph begins in a stub phase with actions such as
  `writePayload`, `resolveImports`, and `jumpOEP`
- after the finite prefix `unpackingPrefix`, execution reaches a quiescent OEP
  state
- from that point on, accepted traces project to a smaller payload graph by
  erasing unpacking noise

The two main practical messages are:

- `eventual_quiescent_image` says a finite unpacking phase can expose a stable
  payload image
- `quiescent_payload_recoverable` says once execution is in the quiescent stage,
  the accepted traces recover the payload semantics after unpacking noise is
  erased

The project now also names the stage boundary itself:

- `stagewise_recoverability_after_unpacking` says any host trace that starts
  with the finite unpacking prefix projects to a payload trace after the prefix
  is erased
- `stagewise_branch_trace_exact` and
  `stagewise_fallthrough_trace_exact` show that, for the two meaningful payload
  behaviors in the toy model, this projection is exact

The new module `ObfuscationMath.Applied.Packing.GraphMutationUnpacker` makes
this unpacking story more realistic by treating `writePayload` as a graph
mutation rather than just as silent trace noise.

- before `writePayload`, the revealed payload graph is `sealed`
- after `writePayload`, the graph moves to `written` and the payload edges are
  now present
- once OEP is reached, the graph is `quiescent`, but the revealed payload graph
  has stabilized

This yields a stronger theorem shape:

- `writePayload_mutates_revealed_graph` says the write step monotonically
  extends the analysis target
- `writePayload_adds_payload_edges` says payload edges are genuinely absent
  before the write and present afterward
- `writePayload_revealed_graph_recovers_future_traces` says that once the write
  has happened, the rest of execution already projects to the newly revealed
  graph, even before the final jump into payload code
- `graph_mutation_stagewise_recoverability_after_unpacking` then closes this
  into the familiar quiescent-stage handoff theorem

The next practical question is when analysis should switch from stub semantics
to payload semantics. The companion module
`ObfuscationMath.Applied.Packing.ToyUnpackerDetection` makes that boundary
explicit:

- `detectFirstQuiescent?` returns `none` on prefixes that stop before OEP
- `detectFirstQuiescent_at_oep` proves the detector returns `some oep` exactly
  on the finite unpacking prefix
- `detectFirstQuiescent_branch_trace` and
  `detectFirstQuiescent_fallthrough_trace` show the detector stays anchored at
  `oep` even when payload behavior follows
- `oep_detection_enables_payload_recovery` ties the detector back into the
  stagewise recovery theorem, so OEP discovery becomes a justified handoff
  point rather than just an operational heuristic

This is the first point where the development starts modeling unpacking as a
real stage in the recovery pipeline rather than assuming the payload graph is
already given.

## Multi-stage unpacker

The next packing layer addresses a more realistic caveat: the first OEP is not
always the final analysis target. The module
`ObfuscationMath.Applied.Packing.MultiStageUnpacker` models a two-round reveal
pipeline:

- `firstRevealPrefix` reaches `stage1OEP`
- `first_reveal_not_yet_quiescent` proves that this first landing point is only
  intermediate, not final
- `secondRevealPrefix` then decodes and jumps into `finalOEP`
- only after the combined `fullRevealPrefix` does execution enter the quiescent
  payload stage

This gives a cleaner mathematical reading of staged protectors:

- `eventual_final_quiescent_image` says the full reveal prefix reaches the
  final OEP
- `multistage_recoverability_after_full_reveal` says host traces that begin
  with the full reveal prefix project to the final payload graph
- `multistage_branch_trace_exact` and
  `multistage_fallthrough_trace_exact` show exact correspondence for the two
  meaningful final payload behaviors

The practical message is simple. OEP detection alone is not always enough. What
matters is whether the current landing point is already quiescent for the final
payload semantics or only an intermediate unpacking stage.

The companion detector module
`ObfuscationMath.Applied.Packing.MultiStageUnpackerDetection` makes that
distinction operational:

- `detectFirstFinalQuiescent?` returns `none` after `firstRevealPrefix`
- `intermediate_oep_detection_is_not_enough` names the reason explicitly: the
  first landing point is not yet final
- `detectFirstFinalQuiescent_at_final_oep` returns `some finalOEP` only after
  the combined `fullRevealPrefix`
- `final_oep_detection_enables_payload_recovery` turns that final detection
  event into a justified handoff to the final payload semantics

So the pipeline now distinguishes three stages rather than two: outer stub,
intermediate landing, and final quiescent payload.

The next practical refinement is dump certification. The module
`ObfuscationMath.Applied.Packing.MultiStageDumpCertification` adds an explicit
predicate `certifiedDumpPoint`:

- `revealStableFrom` means every accepted continuation from a state is already
  reveal-free
- `certifiedDumpPoint` combines quiescence with this reveal-stability property
- `stage1OEP_is_not_certified_dump_point` shows the intermediate landing point
  still admits future reveal steps, so dumping there is not yet justified
- `finalOEP_is_certified_dump_point` shows the final OEP is quiescent and all
  accepted continuations are already payload-level

This is a more engineering-facing statement than OEP detection alone. It says a
good dump point is not merely a control-transfer landmark. It is a state whose
future accepted behavior no longer contains reveal-only transitions.
