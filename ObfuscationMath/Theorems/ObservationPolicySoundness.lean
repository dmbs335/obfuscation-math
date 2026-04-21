import ObfuscationMath.Core.ObservationClassifier

namespace ObfuscationMath.Theorems.ObservationPolicySoundness

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservationClassifier

theorem tau_classification_sound_of_local_policy
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState]
    (p : LocalObservationPolicyBuilder m)
    {src : m.ConcreteState}
    {raw : m.Raw}
    {dst : m.ConcreteState}
    (hmem : List.Mem (raw, dst) (m.step src))
    (hclass : m.classify src raw dst = none) :
    m.project dst = m.project src := by
  exact p.tau_step_preserves_projection hmem hclass

theorem visible_classification_sound_of_local_policy
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState]
    (p : LocalObservationPolicyBuilder m)
    {src : m.ConcreteState}
    {raw : m.Raw}
    {dst : m.ConcreteState}
    {act : m.Visible}
    (hmem : List.Mem (raw, dst) (m.step src))
    (hclass : m.classify src raw dst = some act) :
    observableGraphHasEdge p.semanticGraph (m.project src) act (m.project dst) := by
  exact p.visible_projects_to_semantic hmem hclass

theorem visible_as_tau_overmerge_witness_blocks_sound_local_policy
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState]
    {src : m.ConcreteState}
    {raw : m.Raw}
    {dst : m.ConcreteState}
    (hmem : List.Mem (raw, dst) (m.step src))
    (hclass : m.classify src raw dst = none)
    (hchange : m.project dst ≠ m.project src) :
    ¬ Nonempty (LocalObservationPolicyBuilder m) := by
  intro h
  rcases h with ⟨p⟩
  exact hchange (p.tau_step_preserves_projection hmem hclass)

theorem tau_as_visible_undermerge_witness_blocks_sound_policy_for_graph
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState]
    (g : ObservableGraph m.SemanticState m.Visible)
    {src : m.ConcreteState}
    {raw : m.Raw}
    {dst : m.ConcreteState}
    {act : m.Visible}
    (hmem : List.Mem (raw, dst) (m.step src))
    (hclass : m.classify src raw dst = some act)
    (hnot : ¬ observableGraphHasEdge g (m.project src) act (m.project dst)) :
    ¬ (Exists fun p : LocalObservationPolicyBuilder m => p.semanticGraph = g) := by
  intro h
  rcases h with ⟨p, hp⟩
  subst hp
  exact hnot (p.visible_projects_to_semantic hmem hclass)

end ObfuscationMath.Theorems.ObservationPolicySoundness
