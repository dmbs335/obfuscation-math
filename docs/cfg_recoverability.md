# CFG Recoverability

## Strengthened statement

The project adopts the following statement:

> If control is captured by a finite, control-faithful abstraction, then the
> abstract CFG is recoverable by evaluating one representative per abstract
> control state.

This is stronger and more precise than saying:

> A finite number of deterministic blocks implies CFG recoverability.

That weaker claim is false in general.

## Why finite blocks alone are insufficient

A finite instruction vocabulary or block vocabulary does not prevent the hidden
runtime state from being unbounded. A machine can revisit the same finite set of
blocks while its future branching behavior depends on an unbounded counter or
other latent data. In that setting, block identity alone does not determine the
next CFG edge class.

This is the mathematical reason the project builds the control carrier from both:

- the current block
- a finite abstraction of the latent control data

## Quotient form

The project now includes a more general quotient statement:

> If concrete states admit a finite-index control congruence, then the quotient
> CFG is recoverable from one representative per quotient class.

This is more canonical than the original `alpha`-based presentation because the
theorem only depends on the induced finite partition of control behavior, not on
any particular choice of feature names inside an abstraction function.

## Recoverability as quotient existence

The project now also proves a stronger converse-style statement.

Instead of treating recoverability only as something derived from a congruence,
it introduces a direct finite control quotient witness consisting of:

- a finite class map on concrete states
- a class-level block map
- a class-level next-step map
- equations stating that these maps exactly capture concrete control behavior

The flagship theorem is:

> exact CFG recoverability is equivalent to existence of a finite control
> quotient witness

This matters because it changes the interpretation of the earlier results.
Recoverability is no longer merely a consequence of having guessed the right
abstraction. It is characterized by the existence of a finite quotient that
already closes the control semantics at the class level.

The project now also proves the observational analog:

> exact observable recoverability is equivalent to existence of a finite
> observational quotient witness

This is important because many practical deobfuscation pipelines care about the
visible quotient, not the raw control graph. The new theorem says that even in
that higher-level setting, recoverability is not merely caused by a quotient.
It is exactly the statement that a finite observable quotient already exists.

## Representative-based recovery

The recovery algorithm used here is intentionally simple:

1. Enumerate the finite abstract control-state universe.
2. Pick one representative concrete state for each realized control state.
3. Execute one concrete step from that representative.
4. Project the successor back to the abstract control carrier.

Control-faithfulness is exactly the condition that makes step 3 well defined:
any other representative of the same control state would project to the same
abstract successor.

In the quotient formulation, the same condition appears as congruence closure:
two states in the same class must have the same successor class.

## VPC note

The toy `VPCMini` example should be read as one specialization of the generic
framework. It demonstrates how `(pc, vpc)`-style sensitivity can be modeled as a
finite control-faithful abstraction, but VPC is not baked into the foundational
definitions.

## Observational quotient form

The project now also includes an observational statement:

> If concrete states admit a finite observational congruence, then the
> observable quotient graph is recoverable from one representative per
> observational class.

This is the mathematically right target for many deobfuscation pipelines.
Practical tooling often does not need to preserve every internal interpreter
step. It needs to preserve the visible effect that remains after those internal
steps have been hidden.

That replaces:

- exact one-step control successor

with:

- exact visible successor class after internal mechanics have been hidden

In the observational formulation, the same idea appears one level up: two
states in the same class must have the same visible successor classes.

The toy `OpaquePredicateToy` example should be read as the observational analog:
the junk structure is already hidden, and the recovered object is the visible
quotient graph.

## Deriving observation from tau-labeled steps

In many real obfuscation settings, `observe` is not a primitive semantic
function. What we actually see is a low-level small-step semantics with:

- internal `tau` transitions
- visible transitions

The project now includes a weak-observation layer that derives visible behavior
as:

> `tau* ; visible ; tau*`

This matters because VM handlers, dispatcher shuffles, and opaque-predicate
scaffolding often appear operationally as internal transitions that should not
survive into the recovered quotient graph.

The remaining missing question is then: when is that `tau` versus visible split
actually justified? The project now answers that too. An observation function is
admissible only when there is an `ObservationPolicy` proving three facts:

- `tau` closure does not change the semantic projection
- each classified visible edge projects to a semantic edge
- each semantic edge is realized by some finite `tau* ; visible ; tau*` pattern

The theorem
`observation_function_justified_by_policy`
packages this as an exactness statement for the extracted observation relation.
At the dispatcher VM layer, the corollaries
`dispatcher_tau_edge_is_semantic_stutter` and
`dispatcher_visible_edge_projects_exactly`
show concretely how this criterion is used: dispatcher overhead is internal
because it is semantic stutter, while payload-relevant operations are visible
because they project exactly to semantic edges.

The project now also gives this layer a KAT reading. In
`ObfuscationMath.Core.KAT`, guarded path expressions can be interpreted either
by the host-side weak observation relation or by the recovered semantic graph.
The file `ObfuscationMath.Theorems.KATRewriteCorrectness` proves that, under an
`ObservationPolicy`, these two readings agree:

1. `projectedObservationKATModel` reads an atom through the derived weak
   observation relation
2. `semanticProjectionKATModel` reads the same atom through the semantic graph
3. `projected_observation_atom_exact` proves atom-level exactness
4. `projected_observation_kat_exact` lifts that exactness to all KAT
   expressions
5. `guarded_observation_rewrite_exact` packages the common deobfuscation rewrite
   `test q ; atom a ; test q'`

So dispatcher elimination and similar simplifications can now be justified not
only as quotient recovery, but also as semantics-preserving guarded path
rewrites.

There is now also a general negative companion theorem. If we can exhibit
arbitrarily large families of states that are pairwise distinct under the
current anchor together with the anchor-projected visible support, then no
finite observational quotient can exist. This is formalized as
`no_finite_observational_quotient_of_unbounded_observation_support_family`.

This matters for exactly the kind of cases where analysts expect trouble:
data-dependent dispatch. The example
`DataDependentDispatchImpossible`
keeps the current dispatcher anchor fixed, but makes the emitted visible label
depend on the payload value. Because these visible supports remain pairwise
distinct for arbitrarily many dispatcher states, the development proves that no
finite observational quotient exists for that toy family.

The same logic now covers externalized control as well. Using
`OracleObservationMachine`, the project can model dispatch decisions that depend
on a server-delivered key or on hardware state. The theorems
`no_finite_observational_quotient_of_unbounded_oracle_support_family` and the
examples `ServerKeyDispatchImpossible` and
`HardwareOracleDispatchImpossible` show the general pattern:

- keep the local dispatcher anchor fixed
- let an external oracle inject fresh control-relevant values
- obtain arbitrarily large pairwise distinct support families
- conclude that no finite observable recovery target exists

So these examples are not merely "hard cases." They are mathematically outside
the finite-quotient regime unless the external source is itself abstracted down
to a finite control-relevant carrier.

Control-flow flattening fits this pattern almost verbatim. The dispatcher loop,
selector arithmetic, and case re-entry can be treated as internal `tau`
plumbing, while the recovered visible labels correspond to the semantic block
transitions of the original program. The new flattening corollary says: if this
flattened system admits a finite dispatcher-faithful quotient, then the hidden
semantic CFG and its finite visible trace language are recoverable from one
representative per quotient class.

Inter-procedural recovery now fits the same template too, but with a different
control carrier. The issue is not dispatcher noise but return-context
sensitivity. If a callee `B` is entered from two different call sites in `A`,
then the same callee exit point may have different global successors depending
on the call stack. A quotient over current point alone is therefore not
control-faithful.

The new `InterproceduralMachine` layer makes this explicit. The corresponding
theorem
`finite_call_context_faithful_abstraction_implies_global_cfg_recoverable`
states that a finite abstraction over:

- current global program point
- finite call-context summary

is enough to recover the exact global quotient graph.

The toy `InterproceduralQuotientToy` witnesses the intended failure mode and its
repair:

- `point_only_control_faithfulness_impossible`
  shows that `bExit` alone cannot determine the next point
- `global_cfg_has_left_return_edge`
  and `global_cfg_has_right_return_edge`
  show that once call context is retained, both returns are recovered exactly

What had been missing was a theorem that composes such layers. Real protectors
like Themida do not present packing, flattening, and virtualization in
isolation. They stack them. The new composition layer addresses exactly that:
each protection-removal step is presented as a trace recovery stage, and then
two-stage or three-stage end-to-end recoverability follows by composition.

The newest applied witness strengthens that message. The original
`LayeredProtectionCompositionToy` showed a clean synthetic pipeline. The newer
`ModuleBackedCompositionToy` instead wraps the actual `vmGraph` with a packed
stub, passes through the actual stable practical quotient, and then projects to
the actual semantic dispatcher-erased graph. So the composition theorem is no
longer only a schematic statement. It already supports a small but genuine
module-backed protected pipeline.

There is now also a transduction reading of the same story. In
`ObfuscationMath.Core.TraceTransduction`, each protection layer can be modeled
as a deterministic trace transducer, and `run_compose` shows that layered
protection is literal transducer composition. The theorem file
`ObfuscationMath.Theorems.TransductionComposition` then lifts exact recovery
through these transducers:

1. `TransductionProtectionLayer` packages a recovery layer with an explicit
   deterministic transducer
2. `composeTransductionProtectionLayers` composes such layers at the transducer
   level
3. `compose_exact_transduction_layers` and
   `three_stage_exact_transduction_recovery` prove that exactness survives the
   composition
4. `LayeredProtectionTransductionToy` gives the first witness in which packing
   erasure, flattening erasure, and virtual summarization are all implemented as
   explicit transducers rather than only as postulated trace maps

So the project now has both readings of layered protectors:

- theorem-first: exact trace recovery stages compose
- transduction-first: the protector is a composed trace transformer, and exact
  recovery follows from the exactness of the component transductions

The next witness takes one more step toward realistic protectors. The file
`MultiStageModuleBackedCompositionToy` adds a second reveal round before the
protected VM payload is exposed. This matters because real protectors often
present several apparent OEP-like landings before the final quiescent image is
reached. The new end-to-end theorem shows that once the final revealed payload
is the same module-backed VM target as before, the rest of the quotient-based
recovery pipeline composes unchanged.

The detector layer now closes the loop on that story. The file
`MultiStageModuleBackedDetectionToy` proves that:

- the first landing after partial reveal is not a certified dump point
- the first detected final landing is certified
- and once that certified dump is reached, the composed semantic recovery
  theorem for the protected VM payload can be invoked directly

So the framework now says not only how to recover a layered protected payload,
but also when it is mathematically justified to begin that recovery.

The `WeakOpaquePredicateToy` example demonstrates this viewpoint directly: the
opaque state first moves by an internal `tau` step, then emits the visible
action, and the theorem still recovers the same visible quotient graph by
working through the derived weak observation function.

## From edges to traces

The project now also proves that exact recovery of the observable quotient graph
implies exact recovery of its finite visible trace language.

This matters because many reverse-engineering questions are not naturally phrased
as "what is the next edge?" but rather as:

- which visible action sequences are possible
- whether two obfuscated regions expose the same externally visible behavior
- whether interpreter noise changes only the path shape or also the observable
  trace language

The trace theorem answers these by showing that the recovered quotient graph and
the semantic observable system accept exactly the same finite visible traces.

The development now also pushes this one step further toward infinite-state
semantics. The new files `ObfuscationMath.Core.ObservableSystem`,
`ObfuscationMath.Core.ObservableSystemBisimulation`, and
`ObfuscationMath.Theorems.ObservableSystemCoinductive` no longer assume a
finite carrier or an explicitly enumerated graph. Instead they work with an
arbitrary observable step relation.

The key choice is conservative and useful:

1. a coinductive trace is represented as an infinite stream `Nat -> vis`
2. it is not interpreted by a separate greatest-fixpoint path object
3. instead, a state accepts that infinite trace when it realizes every finite
   prefix of it

This gives a robust infinite-state extension of the current trace layer.

1. `bisimilar_states_have_same_finite_trace_language_system` lifts the ordinary
   finite-trace theorem to arbitrary relation-based systems
2. `finite_trace_equivalence_implies_cotrace_equivalence` then shows that the
   accepted finite-prefix language of every coinductive trace is already
   determined by finite trace equivalence
3. `bisimilar_states_have_same_cotrace_prefix_language` combines the two

So while the quotient-minimization machinery remains intentionally finite, the
semantic observation layer is now already capable of talking about infinite
visible behavior in a mathematically clean way.

## Bisimulation and minimization

The project now also includes an observable bisimulation layer between finite
observable graphs.

This matters because minimization should not be understood as "merge states that
look similar." It should be understood as:

- merge states only when a bisimulation justifies that they expose the same
  visible behavior
- or, more generally, replace one quotient graph by another only when a
  bisimulation relates them

The current `BisimulationMinimizationToy` example is a small witness that
bisimulation preserves the visible trace language. It should be read as the
formal precursor to a later true minimization layer, where bisimulation-justified
state merging becomes an explicit construction.

That explicit construction is now included as an observable graph quotient.

The new quotient layer says:

- start with a finite observable graph
- choose a finite class map
- require that states in the same class have the same projected outgoing
  visible class-successors
- build the quotient graph from one representative per class

The quotient map itself is then proved to be a bisimulation, which gives a
clean mathematical statement of trace-preserving minimization.

The `QuotientMinimizationToy` example is the first direct instance of this:
two duplicated body states are merged into one quotient class, and the quotient
graph is shown to preserve the finite visible trace language of the original.

## Toward actual minimization

The project now also includes a first algorithmic minimization layer for finite
observable graphs.

It does not yet claim a fully proved coarsest-bisimulation algorithm. Instead,
it formalizes the core refinement workflow:

1. start from the one-class partition
2. refine states by their projected visible successor signatures
3. iterate that refinement over the finite node carrier
4. if the resulting partition is stable, build the quotient graph
5. conclude trace-language preservation from the quotient theorem

This is already enough to support an executable mathematical narrative:
partition refinement produces a candidate minimization, and stability upgrades
that candidate into a formally verified trace-preserving quotient.

The project now also proves the fixed-point side of that story:

1. each refinement step only splits classes and never merges them
2. stability is equivalent to one more refinement step leaving the induced
   partition relation unchanged
3. once a partition is stable, any additional bounded refinement steps preserve
   the same state equivalence relation

So the current formalization already captures the semantic notion of
"the algorithm has stopped making progress" even before proving a full global
coarsest-bisimulation theorem.

The project now also attaches an explicit complexity statement to this current
algorithmic layer. The file
`ObfuscationMath.Theorems.ObservableMinimizationComplexity` introduces the
measure `sameClassPairCount`, counting ordered node pairs that still sit in the
same partition class. It then proves:

1. if a partition is unstable, one more refinement step strictly decreases this
   measure
2. the measure is always bounded by `nodes.length * nodes.length`
3. therefore `iterateRefinement` started from `oneClassPartition` stabilizes
   within quadratic many rounds

This is the right formal statement for the current implementation. It is a
machine-checked quadratic round bound for the naive full recomputation loop, not
yet an `O(n log n)` running-time theorem. A true `O(n log n)` result would
require formalizing a different refinement algorithm, closer to Hopcroft-style
splitter management, rather than reusing the present `iterateRefinement`
definition.

The project now also starts that Hopcroft-facing layer explicitly. Instead of
trying to pretend that the existing `iterateRefinement` loop is already an
`O(n log n)` implementation, it introduces a separate abstract complexity model
in `ObfuscationMath.Core.ObservableHopcroftMinimization` and
`ObfuscationMath.Theorems.ObservableHopcroftComplexity`.

The key idea is the standard smaller-half charging argument:

1. when an edge or state is reprocessed, it is charged against the size of the
   current block it belongs to
2. if the scheduler always chooses the smaller half after a split, that block
   size drops by at least a factor of two
3. therefore each individual charge trace has length at most `log2 n + 1`
4. summing over `m` such traces gives the abstract budget
   `m * (log2 n + 1)`

This is the mathematically right statement to pair with Hopcroft's algorithmic
intuition. It does not yet claim that the present executable minimization code
already realizes that scheduler. Instead, it cleanly separates:

1. the current naive refinement loop and its quadratic proof
2. the abstract smaller-half worklist discipline and its `O(m log n)` proof

That separation is useful. It means the codebase now has both the honest
complexity theorem for the current implementation and the correct asymptotic
target theorem for a future concrete Hopcroft-style implementation.

The project now also proves a first canonicality result:

1. every stable partition must refine the bounded minimization candidate
2. if that candidate is itself stable, then it is the coarsest stable partition
3. any two coarsest stable partitions induce the same concrete-state
   equivalence relation

This is not yet a full quotient-isomorphism theorem, but it is already a strong
uniqueness statement. It says that once the minimization candidate stabilizes,
the resulting quotient is canonical at the level that matters most: which
concrete states are identified.

The project now also makes the connection to trace semantics explicit.

It proves that:

1. in any stable partition, states in the same class have the same finite
   visible trace language
2. if a stable partition also merges every trace-equivalent pair, then it is
   the coarsest stable partition
3. any two such trace-quotient partitions induce the same partition relation

This is the clearest current bridge to a Myhill-Nerode interpretation of
deobfuscation. The stable quotient is no longer just operationally reasonable;
it begins to line up with the semantic quotient of finite visible traces.

The project now also proves the first explicit graph-level canonicality result:

1. if two stable partitions induce the same concrete-state equivalence, then
   their realized quotient graphs are isomorphic
2. therefore any two trace-quotient partitions have isomorphic realized
   quotient graphs

This is the point where the theory stops saying only "the same states are
identified" and starts saying "the resulting recovered quotient graph is
canonical up to isomorphism."

The project now also proves a stronger minimality statement:

1. whenever `p` is a coarsest stable partition and `q` is any stable partition,
   the realized quotient graph of `q` admits a surjective edge-preserving map
   onto the realized quotient graph of `p`
2. therefore a stable `minimizationCandidate` is not only canonical up to
   isomorphism; it is the minimal stable quotient that every other stable
   quotient factors through

This is the first place where the minimization story becomes genuinely
universal-algebraic: all other stable quotients collapse onto the same minimal
observable quotient.

The project now packages this as an explicit universal property:

1. `TerminalStableQuotient` is a stable quotient that every other stable
   quotient factors onto
2. every coarsest stable partition is terminal
3. every trace quotient is terminal
4. if the bounded `minimizationCandidate` is stable, it is terminal too

This is a clean categorical reading of the current theory. The minimal recovered
observable quotient is not just smallest-looking or unique-looking. It is the
canonical terminal target of all stable quotient recoveries.

The project now also repackages this as an explicit trace-equivalence quotient
statement:

1. `TraceQuotientUniversalWitness` is a finite partition that is exact for
   finite visible trace equivalence
2. the same witness is also terminal among stable observable quotients
3. existence of such a witness is equivalent to existence of a trace quotient
   partition
4. any two such witnesses yield isomorphic realized quotient graphs

So the current Myhill-Nerode-style message is no longer just informal. It is
now represented directly as a Lean-level witness type for canonical finite
trace quotients.

The project now also exposes the same story in residual-language form:

1. each state `s` has a residual finite visible trace language
2. two states are trace-equivalent exactly when those residual languages are
   equal
3. `ResidualTraceQuotientUniversalWitness` is a finite partition exact for
   residual-language equality and terminal among stable quotients

This is the closest current analogue to the classic automata-theoretic
intuition: the recovered canonical quotient can be read as a finite quotient of
residual trace languages.

The project now also shows how the observable quotient graph interacts with
those residual languages:

1. each realized quotient class carries a residual trace language
2. taking a one-symbol derivative of that language is equivalent to following
   the corresponding labeled outgoing quotient-graph edges
3. the quotient graph therefore acts as a finite derivative decomposition of
   the residual-language semantics

This is an important step because it moves the theory from "there exists a
canonical partition of behaviors" to "the recovered finite graph really behaves
like a finite residual-language machine."

The project now makes that last sentence literal:

1. `ResidualTraceMachine` packages a state space, residual-language semantics,
   and a transition relation exact for one-symbol derivatives
2. every stable observable quotient induces such a machine
3. every residual quotient witness induces a canonical residual machine
4. any two canonical residual machines are isomorphic
5. every stable quotient residual machine factors through the canonical one
6. so the canonical residual machine is terminal among stable quotient
   residual machines
7. and because every such factor map is surjective, the canonical residual
   machine is also minimal in state count among stable quotient residual
   machines

So the current endpoint is stronger than "there is a canonical quotient graph."
It is now reasonable to say: the recovered canonical object is a finite
residual-language machine with a direct universal property.

The project now also gives that machine a regex-theoretic reading:

1. `ResidualRegex` and `regexDerivative` provide a derivative calculus over
   finite visible traces
2. `ResidualRegexPresentation` lets us present each residual-machine state by a
   regex expression
3. `regexPresentation_step_cover_exact` says one-symbol machine successors are
   exactly the derivative cover of the source expression
4. `regexPresentation_accepts_iff_nullable_derivativeTrace` reduces recovered
   trace membership to derivative nullability
5. `regexPresentations_trace_distinguishes_iff_nullable_derivative_ne` turns a
   distinguishing-trace question into disagreement of derivative nullability
6. `ResidualRegexSeparatingWitness` packages that disagreement as an explicit
   separating regex witness
7. `effective_recovered_change_iff_exists_regex_separator` says recovered
   semantic change is equivalent to existence of such a witness
8. `minimal_recovered_distinguishing_trace_yields_minimal_derivative_depth`
   upgrades shortest distinguishing traces into shortest derivative-depth
   separators

So the recovered quotient can now be read in two compatible ways: as a
canonical residual machine and as a derivative-driven regular-expression
presentation of observable behavior.

The project now also turns that canonical object into a diff target. The file
`ObfuscationMath.Theorems.ObfuscationAwareDiff` defines two layers of
obfuscation-aware semantic difference.

At the raw observable-graph level:

1. `noEffectiveGraphChange` means two chosen start states accept the same finite
   visible trace language
2. `effectiveGraphChange` means this equivalence fails
3. `effective_graph_change_iff_exists_distinguishing_trace` proves that failure
   is witnessed by a concrete finite visible trace accepted on one side and
   rejected on the other

At the recovered canonical level:

1. `noEffectiveRecoveredChange` compares states of residual trace machines by
   exact language equality
2. `effectiveRecoveredChange` is the negation of that equality
3. `effective_recovered_change_iff_exists_distinguishing_trace` gives the same
   finite-trace witness theorem
4. `no_effective_recovered_change_of_canonical_isomorphism` says that if the
   canonical recovered residual machines are isomorphic, then matched states
   exhibit no effective change

This matters for practical reverse engineering. It says the right notion of
"real diff" is not raw protected-code difference. It is difference in the
recovered observable language after the obfuscation-removal pipeline has been
factored through the canonical quotient machinery. When that difference is
real, the framework now promises a finite distinguishing trace rather than only
a nonconstructive statement that the binaries are "not equivalent."

## Applied VM reading

The project now also includes a concrete VM-style quotient example.

The example is intentionally small, but it captures a practical deobfuscation
lesson:

1. grouping states only by a coarse role such as "entry" or "branch" is too
   weak
2. after one refinement round, branch states separate, but the two entry states
   are still merged because their immediate successor classes still coincide
3. after two refinement rounds, the recovered partition matches the practical
   quotient that keeps the latent branch summary and ignores only irrelevant
   entry noise

This is exactly the engineering interpretation of the finite-quotient story:
the problem is not to recover every hidden bit, but to refine until the
control-relevant quotient becomes stable.

The new dispatcher-flavored VM example makes that interpretation sharper.

There, the latent branch bit sits behind three layers of control structure:

1. an entry dispatcher
2. a push handler
3. a branch dispatcher

As a result, the refinement loop reveals the practical split gradually:

1. one round is enough to distinguish the branch-dispatch states
2. two rounds distinguish the push handlers
3. three rounds distinguish the entry dispatch states while still ignoring
   clean versus dirty entry noise

This is a good practical heuristic for real VM deobfuscation work: the number
of refinement rounds needed before a quotient stabilizes can reflect how deeply
the control-relevant state is buried behind dispatcher or handler structure.

The new weak-dispatcher VM example pushes this one step closer to practice.

Instead of exposing the entry-dispatch step directly, it hides that step as an
internal `tau` move and recovers visible behavior through the derived weak
observation function. The important point is that the control quotient does not
change:

1. zero-entry states and their push handler still collapse to a single visible
   quotient class
2. nonzero-entry states and their push handler do the same
3. the recovered observable graph still exposes the same two semantic traces,
   `[pushLit, jumpZero]` and `[pushLit, add]`

So the current practical message is stronger than before: when dispatcher
plumbing is operationally internal, the right quotient can still be recovered
at the weak-observation level without reintroducing that hidden machinery into
the recovered control graph.

The new semantic-projection layer sharpens this again.

Instead of only comparing two recovered quotients, it classifies host VM edges
directly:

1. `loadHandler` and `dispatch` project to internal semantic no-ops
2. `pushLit`, `jumpZero`, and `add` project to genuine semantic edges
3. therefore every accepted host-level dispatcher trace projects to an accepted
   trace in a compact semantic graph

This is close to the practical deobfuscation workflow we actually want. Once we
decide which host actions are interpreter plumbing, the remaining execution can
be pushed through a much smaller semantic graph without losing the visible
branch behavior that matters.

The newest step makes this even closer to an actual recovery pipeline.

It no longer talks only about the original noisy host graph. It also shows that
the recovered practical quotient graph itself still factors into that smaller
semantic graph. In other words:

1. recover a stable practical quotient from the host graph
2. classify practical classes by their semantic role
3. project the recovered practical traces into a smaller semantic graph

This is a useful engineering shape. It says the quotient we recover from
deobfuscation need not be the final object. It can be an intermediate graph
that is still semantically compressible in a principled way.

The new toy unpacker pushes the pipeline one stage earlier.

Instead of starting from an already available host graph, it models a finite
stub phase that writes the payload, resolves imports, and jumps to OEP before
the payload semantics become visible.

The point is not to solve real packers outright. The point is to isolate the
kind of theorem we need:

1. a finite unpacking prefix reaches a quiescent image
2. after that point, traces project to a smaller payload graph
3. so payload recovery can be justified from the quiescent stage onward

The new stagewise theorem sharpens that statement again. It now says:

1. prepend the finite unpacking prefix
2. run any accepted packed-host trace
3. erase the unpacking noise
4. what remains is an accepted payload trace

For the two meaningful payload behaviors in the toy model, the development even
proves exact equivalence, not just one-way projection.

This is a useful next abstraction boundary for practice. It says unpacking is
not outside the theory; it can be modeled as a finite staging layer that feeds
into the same recoverability machinery used for the revealed payload.

The graph-mutation extension sharpens that point. In a real unpacker,
`writePayload` is not merely an internal action on a fixed CFG. It changes which
payload edges even exist. The module
`ObfuscationMath.Applied.Packing.GraphMutationUnpacker` models this by giving
the recovery target its own reveal stage:

1. `sealed`: no payload edges are present yet
2. `written`: `writePayload` has added the payload edges
3. `quiescent`: the revealed graph has stabilized and recovery may hand off

The theorem `writePayload_revealed_graph_recovers_future_traces` is the new
extension point. It says that once the write has happened, the correct recovery
target is already the mutated graph itself. So unpacking is not just hiding a
pre-existing graph. It is actively constructing the graph later stages analyze.

The next practical layer is quiescence detection. The new detector module does
not try to solve realistic OEP discovery in all binaries. Instead it isolates
the theorem shape we want: prefixes before OEP return `none`, the unpacking
prefix returns `some oep`, and once that quiescent handoff point is detected,
stagewise payload recovery is justified. This is exactly the kind of bridge
needed between an operational unpacker workflow and the quotient-based recovery
theory developed above.

The new multi-stage unpacker sharpens the operational point again. Some
protectors have an early landing point that looks like OEP but is only an
intermediate reveal stage. The theory now models that situation explicitly:

1. a first reveal prefix reaches an intermediate OEP
2. that intermediate point is not yet quiescent for the final payload
3. a second reveal prefix reaches the final OEP
4. only then does the usual payload recoverability theorem apply

This matters in practice because it separates two different questions that are
often conflated in unpacking workflows: "did control leave the outer stub?" and
"has the final payload image stabilized enough for semantic recovery?" The
multi-stage model says the second question is the one recoverability really
cares about.

The detector layer now makes that distinction executable inside the toy model.
After the first reveal prefix the detector still returns `none`, because the
intermediate OEP is not yet quiescent for the final payload. Only after the
full reveal prefix does it return `some finalOEP`, and only then does the
payload recovery theorem fire. This is a good abstraction of a practical
unpacking lesson: an early transfer of control can be a tempting dump point,
but the semantically justified dump point is the first quiescent state of the
final payload, not merely the first visible landing site.

The new certification layer pushes the same point one step further. It
formalizes a dump point not just as a detected quiescent state, but as a state
whose future accepted behavior is already reveal-free. In the multi-stage toy
model, the intermediate OEP fails this test because more reveal actions remain,
while the final OEP passes it. This is close to the engineering intuition
behind real unpacking workflows: the right dump point is the first state from
which continuing execution no longer changes what code is being revealed.
