import ObfuscationMath.Theorems.ControlQuotientExistence
import ObfuscationMath.Theorems.ObservationalQuotientExistence

namespace ObfuscationMath.Theorems.ImpossibilityCharacterization

open ObfuscationMath.Core.Machine
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ControlQuotientWitness
open ObfuscationMath.Core.ObservationalQuotientWitness
open ObfuscationMath.Theorems.ControlQuotientExistence
open ObfuscationMath.Theorems.ObservationalQuotientExistence

private theorem length_le_of_nodup_subset
    {alpha : Type}
    [DecidableEq alpha]
    {left right : List alpha}
    (hleft : List.Nodup left)
    (hsubset : left ⊆ right) :
    left.length <= right.length := by
  induction right generalizing left with
  | nil =>
      cases left with
      | nil =>
          simp
      | cons a tail =>
          have : a ∈ ([] : List alpha) := hsubset (List.mem_cons_self _ _)
          cases this
  | cons a rest ih =>
      by_cases ha : a ∈ left
      · have hleftErase : List.Nodup (left.erase a) := List.Nodup.erase a hleft
        have hsubsetErase : left.erase a ⊆ rest := by
          intro x hx
          have hxLeft : x ∈ left := List.mem_of_mem_erase hx
          have hxRight : x ∈ a :: rest := hsubset hxLeft
          have hxNe : x ≠ a := ((List.Nodup.mem_erase_iff hleft).1 hx).1
          rcases List.mem_cons.1 hxRight with hEq | hxRest
          · exact False.elim (hxNe hEq)
          · exact hxRest
        have hlen : (left.erase a).length <= rest.length := ih hleftErase hsubsetErase
        calc
          left.length = (left.erase a).length + 1 := by
            rw [List.length_erase_of_mem ha]
            exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (List.length_pos_of_mem ha))).symm
          _ <= rest.length + 1 := Nat.succ_le_succ hlen
          _ = (a :: rest).length := by simp
      · have hsubsetRest : left ⊆ rest := by
          intro x hx
          have hxRight : x ∈ a :: rest := hsubset hx
          rcases List.mem_cons.1 hxRight with hEq | hxRest
          · exact False.elim (ha (hEq ▸ hx))
          · exact hxRest
        have hlen : left.length <= rest.length := ih hleft hsubsetRest
        exact Nat.le_trans hlen (Nat.le_succ _)

def controlSignature
    {m : Machine}
    (s : m.ConcreteState) : Prod m.Block (Option m.Block) :=
  (m.block s, Option.map m.block (m.step s))

theorem same_class_same_controlSignature
    {m : Machine}
    (w : FiniteControlQuotientWitness m)
    {s1 s2 : m.ConcreteState} :
    w.classOf s1 = w.classOf s2 ->
      controlSignature s1 = controlSignature s2 := by
  intro hclass
  apply Prod.ext
  · exact same_class_same_block w hclass
  · have hnext := same_class_same_next w hclass
    cases hs1 : m.step s1 <;> cases hs2 : m.step s2 <;>
      simp [controlSignature, hs1, hs2] at hnext ⊢
    exact same_class_same_block w hnext

theorem control_signature_family_cardinality_bound
    {m : Machine}
    (w : FiniteControlQuotientWitness m)
    [DecidableEq w.Class]
    (xs : List m.ConcreteState) :
    List.Pairwise (fun s1 s2 => controlSignature s1 ≠ controlSignature s2) xs ->
      xs.length <= w.classes.length := by
  intro hpair
  have hpairClasses :
      List.Pairwise (fun q1 q2 : w.Class => q1 ≠ q2) (xs.map w.classOf) := by
    exact hpair.map w.classOf (fun s1 s2 hsig => by
      intro hclass
      exact hsig (same_class_same_controlSignature w hclass))
  have hnodupClasses : List.Nodup (xs.map w.classOf) := by
    simpa [List.Nodup] using hpairClasses
  have hsubset : (xs.map w.classOf) ⊆ w.classes := by
    intro q hq
    rcases List.mem_map.1 hq with ⟨s, _, rfl⟩
    exact w.class_mem s
  have hbound := length_le_of_nodup_subset hnodupClasses hsubset
  simpa using hbound

def hasUnboundedControlSignatureFamily
    (m : Machine) : Prop :=
  forall bound : Nat,
    Exists fun xs : List m.ConcreteState =>
      bound < xs.length /\
      List.Pairwise (fun s1 s2 => controlSignature s1 ≠ controlSignature s2) xs

theorem no_finite_control_quotient_of_unbounded_control_signature_family
    {m : Machine}
    (hfamily : hasUnboundedControlSignatureFamily m) :
    ¬ finiteControlQuotientExists m := by
  intro hquot
  rcases hquot with ⟨w⟩
  let _ : DecidableEq w.Class := Classical.typeDecidableEq w.Class
  let bound := w.classes.length
  rcases hfamily bound with ⟨xs, hlarge, hpair⟩
  have hbound := control_signature_family_cardinality_bound w xs hpair
  exact Nat.not_lt_of_ge hbound hlarge

theorem not_exact_cfg_recoverable_of_unbounded_control_signature_family
    {m : Machine}
    (hfamily : hasUnboundedControlSignatureFamily m) :
    ¬ exactCfgRecoverable m := by
  intro hrecover
  have hquot : finiteControlQuotientExists m :=
    (exact_cfg_recoverable_iff_finite_control_quotient_exists).1 hrecover
  exact no_finite_control_quotient_of_unbounded_control_signature_family hfamily hquot

def anchorProjectedObserve
    {m : ObservationMachine}
    (s : m.ConcreteState) : List (Prod m.Visible m.Anchor) :=
  (m.observe s).map fun observation => (observation.1, m.anchor observation.2)

def observationSupportEquivalent
    {m : ObservationMachine}
    (s1 s2 : m.ConcreteState) : Prop :=
  m.anchor s1 = m.anchor s2 /\
    forall edge : Prod m.Visible m.Anchor,
      List.Mem edge (anchorProjectedObserve s1) <->
        List.Mem edge (anchorProjectedObserve s2)

theorem same_class_implies_observationSupportEquivalent
    {m : ObservationMachine}
    (w : FiniteObservationalQuotientWitness m)
    {s1 s2 : m.ConcreteState} :
    w.classOf s1 = w.classOf s2 ->
      observationSupportEquivalent s1 s2 := by
  intro hclass
  constructor
  · exact same_class_same_anchor w hclass
  · intro edge
    constructor
    · intro hmem
      rcases List.mem_map.1 hmem with ⟨obs1, hobs1, hedgeEdge⟩
      cases hedgeEdge
      have hclassMem :
          List.Mem (obs1.1, w.classOf obs1.2)
            ((m.observe s1).map fun observation => (observation.1, w.classOf observation.2)) := by
        exact List.mem_map.2 ⟨obs1, hobs1, rfl⟩
      have hclassMem' :
          List.Mem (obs1.1, w.classOf obs1.2)
            ((m.observe s2).map fun observation => (observation.1, w.classOf observation.2)) :=
        (same_class_same_projectedObserve w hclass (obs1.1, w.classOf obs1.2)).1 hclassMem
      rcases List.mem_map.1 hclassMem' with ⟨obs2, hobs2, hedge2⟩
      have hvis : obs2.1 = obs1.1 := (Prod.mk.inj hedge2).1
      have htargetClass : w.classOf obs2.2 = w.classOf obs1.2 := (Prod.mk.inj hedge2).2
      have htargetAnchor : m.anchor obs2.2 = m.anchor obs1.2 :=
        same_class_same_anchor w htargetClass
      apply List.mem_map.2
      refine ⟨obs2, hobs2, ?_⟩
      apply Prod.ext
      · exact hvis
      · exact htargetAnchor
    · intro hmem
      rcases List.mem_map.1 hmem with ⟨obs2, hobs2, hedgeEdge⟩
      cases hedgeEdge
      have hclassMem :
          List.Mem (obs2.1, w.classOf obs2.2)
            ((m.observe s2).map fun observation => (observation.1, w.classOf observation.2)) := by
        exact List.mem_map.2 ⟨obs2, hobs2, rfl⟩
      have hclassMem' :
          List.Mem (obs2.1, w.classOf obs2.2)
            ((m.observe s1).map fun observation => (observation.1, w.classOf observation.2)) :=
        (same_class_same_projectedObserve w hclass (obs2.1, w.classOf obs2.2)).2 hclassMem
      rcases List.mem_map.1 hclassMem' with ⟨obs1, hobs1, hedge1⟩
      have hvis : obs1.1 = obs2.1 := (Prod.mk.inj hedge1).1
      have htargetClass : w.classOf obs1.2 = w.classOf obs2.2 := (Prod.mk.inj hedge1).2
      have htargetAnchor : m.anchor obs1.2 = m.anchor obs2.2 :=
        same_class_same_anchor w htargetClass
      apply List.mem_map.2
      refine ⟨obs1, hobs1, ?_⟩
      apply Prod.ext
      · exact hvis
      · exact htargetAnchor

theorem observation_support_family_cardinality_bound
    {m : ObservationMachine}
    (w : FiniteObservationalQuotientWitness m)
    [DecidableEq w.Class]
    (xs : List m.ConcreteState) :
    List.Pairwise (fun s1 s2 => ¬ observationSupportEquivalent s1 s2) xs ->
      xs.length <= w.classes.length := by
  intro hpair
  have hpairClasses :
      List.Pairwise (fun q1 q2 : w.Class => q1 ≠ q2) (xs.map w.classOf) := by
    exact hpair.map w.classOf (fun s1 s2 hdist => by
      intro hclass
      exact hdist (same_class_implies_observationSupportEquivalent w hclass))
  have hnodupClasses : List.Nodup (xs.map w.classOf) := by
    simpa [List.Nodup] using hpairClasses
  have hsubset : (xs.map w.classOf) ⊆ w.classes := by
    intro q hq
    rcases List.mem_map.1 hq with ⟨s, _, rfl⟩
    exact w.class_mem s
  have hbound := length_le_of_nodup_subset hnodupClasses hsubset
  simpa using hbound

def hasUnboundedObservationSupportFamily
    (m : ObservationMachine) : Prop :=
  forall bound : Nat,
    Exists fun xs : List m.ConcreteState =>
      bound < xs.length /\
      List.Pairwise (fun s1 s2 => ¬ observationSupportEquivalent s1 s2) xs

theorem no_finite_observational_quotient_of_unbounded_observation_support_family
    {m : ObservationMachine}
    (hfamily : hasUnboundedObservationSupportFamily m) :
    ¬ finiteObservationalQuotientExists m := by
  intro hquot
  rcases hquot with ⟨w⟩
  let _ : DecidableEq w.Class := Classical.typeDecidableEq w.Class
  let bound := w.classes.length
  rcases hfamily bound with ⟨xs, hlarge, hpair⟩
  have hbound := observation_support_family_cardinality_bound w xs hpair
  exact Nat.not_lt_of_ge hbound hlarge

theorem not_exact_observable_recoverable_of_unbounded_observation_support_family
    {m : ObservationMachine}
    (hfamily : hasUnboundedObservationSupportFamily m) :
    ¬ exactObservableRecoverable m := by
  intro hrecover
  have hquot : finiteObservationalQuotientExists m :=
    (exact_observable_recoverable_iff_finite_observational_quotient_exists).1 hrecover
  exact no_finite_observational_quotient_of_unbounded_observation_support_family hfamily hquot

end ObfuscationMath.Theorems.ImpossibilityCharacterization
