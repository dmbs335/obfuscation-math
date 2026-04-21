import ObfuscationMath.Core.ObservationalQuotientWitness
import ObfuscationMath.Theorems.ObservationalRecoverability

namespace ObfuscationMath.Theorems.ObservationalQuotientExistence

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservationalCongruence
open ObfuscationMath.Core.ObservationalQuotientWitness
open ObfuscationMath.Theorems.ObservationalRecoverability

def finiteObservationalRecoverable (m : ObservationMachine) : Prop :=
  Nonempty (ObservationalCongruence m)

def exactObservableRecoverable (m : ObservationMachine) : Prop :=
  Exists fun c : ObservationalCongruence m =>
    @observableGraphRecoverable m c
      (Classical.typeDecidableEq c.Class)
      (Classical.typeDecidableEq m.Visible)

def finiteObservationalQuotientExists (m : ObservationMachine) : Prop :=
  Nonempty (FiniteObservationalQuotientWitness m)

noncomputable def anchorOfCongruence
    {m : ObservationMachine}
    (c : ObservationalCongruence m) :
    c.Class -> m.Anchor :=
  fun q =>
    let _ : Decidable (Exists fun s => c.classOf s = q) := Classical.propDecidable _
    if h : Exists fun s => c.classOf s = q then
      m.anchor (Classical.choose h)
    else
      m.anchor m.initial

theorem anchorOfCongruence_exact
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    (s : m.ConcreteState) :
    anchorOfCongruence c (c.classOf s) = m.anchor s := by
  have hreal : Exists fun u => c.classOf u = c.classOf s := ⟨s, rfl⟩
  simpa [anchorOfCongruence, hreal] using
    c.same_class_same_anchor (Classical.choose_spec hreal)

noncomputable def observeOfCongruence
    {m : ObservationMachine}
    (c : ObservationalCongruence m) :
    c.Class -> List (Prod m.Visible c.Class) :=
  fun q =>
    let _ : Decidable (Exists fun s => c.classOf s = q) := Classical.propDecidable _
    if h : Exists fun s => c.classOf s = q then
      projectedObserve c (Classical.choose h)
    else
      []

theorem observeOfCongruence_exact
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    (s : m.ConcreteState)
    (edge : Prod m.Visible c.Class) :
    List.Mem edge (observeOfCongruence c (c.classOf s)) <->
      List.Mem edge ((m.observe s).map (fun observation => (observation.1, c.classOf observation.2))) := by
  have hreal : Exists fun u => c.classOf u = c.classOf s := ⟨s, rfl⟩
  simpa [observeOfCongruence, hreal, projectedObserve] using
    (c.observe_class_faithful (Classical.choose_spec hreal) edge)

noncomputable def quotientWitnessOfObservationalCongruence
    {m : ObservationMachine}
    (c : ObservationalCongruence m) : FiniteObservationalQuotientWitness m where
  Class := c.Class
  classOf := c.classOf
  classes := c.classes
  class_mem := c.class_mem
  anchorOf := anchorOfCongruence c
  anchor_exact := anchorOfCongruence_exact c
  observeOf := observeOfCongruence c
  observe_exact := observeOfCongruence_exact c

noncomputable def representativeOfObservationalWitness
    {m : ObservationMachine}
    (w : FiniteObservationalQuotientWitness m)
    (q : w.Class) : m.ConcreteState :=
  let _ : Decidable (Exists fun s => w.classOf s = q) := Classical.propDecidable _
  if h : Exists fun s => w.classOf s = q then
    Classical.choose h
  else
    m.initial

theorem representativeOfObservationalWitness_exact
    {m : ObservationMachine}
    (w : FiniteObservationalQuotientWitness m)
    {q : w.Class}
    (hq : Exists fun s => w.classOf s = q) :
    w.classOf (representativeOfObservationalWitness w q) = q := by
  simpa [representativeOfObservationalWitness, hq] using Classical.choose_spec hq

noncomputable def congruenceOfObservationalQuotientWitness
    {m : ObservationMachine}
    (w : FiniteObservationalQuotientWitness m) : ObservationalCongruence m where
  Class := w.Class
  classOf := w.classOf
  classes := w.classes
  class_mem := w.class_mem
  representatives := w.classes.map (representativeOfObservationalWitness w)
  covers_class := by
    intro q hq
    refine ⟨representativeOfObservationalWitness w q, ?_, representativeOfObservationalWitness_exact w hq⟩
    apply List.mem_map.mpr
    rcases hq with ⟨s, hs⟩
    exact ⟨q, by simpa [hs] using w.class_mem s, rfl⟩
  same_class_same_anchor := by
    intro s1 s2 h
    exact ObfuscationMath.Core.ObservationalQuotientWitness.same_class_same_anchor w h
  observe_class_faithful := by
    intro s1 s2 h edge
    exact ObfuscationMath.Core.ObservationalQuotientWitness.same_class_same_projectedObserve w h edge

theorem exact_observable_recoverable_of_finite_observational_recoverable
    {m : ObservationMachine} :
    finiteObservationalRecoverable m -> exactObservableRecoverable m := by
  intro h
  rcases h with ⟨c⟩
  let _ : DecidableEq c.Class := Classical.typeDecidableEq c.Class
  let _ : DecidableEq m.Visible := Classical.typeDecidableEq m.Visible
  exact ⟨c, finite_observational_congruence_implies_observable_recoverable c⟩

theorem finite_observational_recoverable_of_exact_observable_recoverable
    {m : ObservationMachine} :
    exactObservableRecoverable m -> finiteObservationalRecoverable m := by
  intro h
  rcases h with ⟨c, _⟩
  exact ⟨c⟩

theorem exact_observable_recoverable_iff_finite_observational_recoverable
    {m : ObservationMachine} :
    exactObservableRecoverable m <-> finiteObservationalRecoverable m := by
  constructor
  · exact finite_observational_recoverable_of_exact_observable_recoverable
  · exact exact_observable_recoverable_of_finite_observational_recoverable

theorem finite_observational_quotient_exists_of_finite_observational_recoverable
    {m : ObservationMachine} :
    finiteObservationalRecoverable m -> finiteObservationalQuotientExists m := by
  intro h
  rcases h with ⟨c⟩
  exact ⟨quotientWitnessOfObservationalCongruence c⟩

theorem finite_observational_recoverable_of_finite_observational_quotient_exists
    {m : ObservationMachine} :
    finiteObservationalQuotientExists m -> finiteObservationalRecoverable m := by
  intro h
  rcases h with ⟨w⟩
  exact ⟨congruenceOfObservationalQuotientWitness w⟩

theorem finite_observational_recoverable_iff_finite_observational_quotient_exists
    {m : ObservationMachine} :
    finiteObservationalRecoverable m <-> finiteObservationalQuotientExists m := by
  constructor
  · exact finite_observational_quotient_exists_of_finite_observational_recoverable
  · exact finite_observational_recoverable_of_finite_observational_quotient_exists

theorem exact_observable_recoverable_of_finite_observational_quotient_exists
    {m : ObservationMachine} :
    finiteObservationalQuotientExists m -> exactObservableRecoverable m := by
  intro h
  have hrecoverable : finiteObservationalRecoverable m :=
    finite_observational_recoverable_of_finite_observational_quotient_exists h
  exact exact_observable_recoverable_of_finite_observational_recoverable hrecoverable

theorem finite_observational_quotient_exists_of_exact_observable_recoverable
    {m : ObservationMachine} :
    exactObservableRecoverable m -> finiteObservationalQuotientExists m := by
  intro h
  have hrecoverable : finiteObservationalRecoverable m :=
    finite_observational_recoverable_of_exact_observable_recoverable h
  exact finite_observational_quotient_exists_of_finite_observational_recoverable hrecoverable

theorem exact_observable_recoverable_iff_finite_observational_quotient_exists
    {m : ObservationMachine} :
    exactObservableRecoverable m <-> finiteObservationalQuotientExists m := by
  constructor
  · exact finite_observational_quotient_exists_of_exact_observable_recoverable
  · exact exact_observable_recoverable_of_finite_observational_quotient_exists

end ObfuscationMath.Theorems.ObservationalQuotientExistence
