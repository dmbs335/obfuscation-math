import ObfuscationMath.Core.ObservationClassifier

namespace ObfuscationMath.Theorems.ObservationFunctionJustification

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservationClassifier

theorem observation_function_justified_by_policy
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState]
    (p : ObservationPolicy m)
    (src : m.ConcreteState)
    (act : m.Visible)
    (q : m.SemanticState) :
    List.Mem (act, q) (projectedWeakObserve (m := m) src) <->
      observableGraphHasEdge p.semanticGraph (m.project src) act q := by
  simpa using projected_weakObserve_exact p src act q

theorem observation_function_justified_by_local_rules
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState]
    (p : LocalObservationPolicyBuilder m)
    (src : m.ConcreteState)
    (act : m.Visible)
    (q : m.SemanticState) :
    List.Mem (act, q) (projectedWeakObserve (m := m) src) <->
      observableGraphHasEdge p.semanticGraph (m.project src) act q := by
  simpa using
    projected_weakObserve_exact
      (p := p.toObservationPolicy)
      src
      act
      q

end ObfuscationMath.Theorems.ObservationFunctionJustification
