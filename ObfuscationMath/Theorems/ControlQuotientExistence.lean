import ObfuscationMath.Core.ControlQuotientWitness
import ObfuscationMath.Theorems.CongruenceRecoverability

namespace ObfuscationMath.Theorems.ControlQuotientExistence

open ObfuscationMath.Core.Machine
open ObfuscationMath.Core.CFG
open ObfuscationMath.Core.Congruence
open ObfuscationMath.Core.ControlQuotientWitness
open ObfuscationMath.Theorems.CongruenceRecoverability

def finiteControlRecoverable (m : Machine) : Prop :=
  Nonempty (ControlCongruence m)

def exactCfgRecoverable (m : Machine) : Prop :=
  Exists fun c : ControlCongruence m =>
    @quotientCfgRecoverable m c (Classical.typeDecidableEq c.Class)

def finiteControlQuotientExists (m : Machine) : Prop :=
  Nonempty (FiniteControlQuotientWitness m)

noncomputable def blockOfCongruence
    {m : Machine}
    (c : ControlCongruence m) :
    c.Class -> m.Block :=
  fun q =>
    let _ : Decidable (Exists fun s => c.classOf s = q) := Classical.propDecidable _
    if h : Exists fun s => c.classOf s = q then
      m.block (Classical.choose h)
    else
      m.block m.initial

theorem blockOfCongruence_exact
    {m : Machine}
    (c : ControlCongruence m)
    (s : m.ConcreteState) :
    blockOfCongruence c (c.classOf s) = m.block s := by
  have hreal : Exists fun u => c.classOf u = c.classOf s := ⟨s, rfl⟩
  simpa [blockOfCongruence, hreal] using
    c.same_class_same_block (Classical.choose_spec hreal)

noncomputable def nextOfCongruence
    {m : Machine}
    (c : ControlCongruence m) :
    c.Class -> Option c.Class :=
  fun q =>
    let _ : Decidable (Exists fun s => c.classOf s = q) := Classical.propDecidable _
    if h : Exists fun s => c.classOf s = q then
      Option.map c.classOf (m.step (Classical.choose h))
    else
      none

theorem nextOfCongruence_exact
    {m : Machine}
    (c : ControlCongruence m)
    (s : m.ConcreteState) :
    nextOfCongruence c (c.classOf s) = Option.map c.classOf (m.step s) := by
  have hreal : Exists fun u => c.classOf u = c.classOf s := ⟨s, rfl⟩
  simpa [nextOfCongruence, hreal] using
    c.step_class_faithful (Classical.choose_spec hreal)

noncomputable def quotientWitnessOfCongruence
    {m : Machine}
    (c : ControlCongruence m) : FiniteControlQuotientWitness m where
  Class := c.Class
  classOf := c.classOf
  classes := c.classes
  class_mem := c.class_mem
  blockOf := blockOfCongruence c
  block_exact := blockOfCongruence_exact c
  next := nextOfCongruence c
  next_exact := nextOfCongruence_exact c

noncomputable def representativeOfWitness
    {m : Machine}
    (w : FiniteControlQuotientWitness m)
    (q : w.Class) : m.ConcreteState :=
  let _ : Decidable (Exists fun s => w.classOf s = q) := Classical.propDecidable _
  if h : Exists fun s => w.classOf s = q then
    Classical.choose h
  else
    m.initial

theorem representativeOfWitness_exact
    {m : Machine}
    (w : FiniteControlQuotientWitness m)
    {q : w.Class}
    (hq : Exists fun s => w.classOf s = q) :
    w.classOf (representativeOfWitness w q) = q := by
  simpa [representativeOfWitness, hq] using Classical.choose_spec hq

noncomputable def congruenceOfQuotientWitness
    {m : Machine}
    (w : FiniteControlQuotientWitness m) : ControlCongruence m where
  Class := w.Class
  classOf := w.classOf
  classes := w.classes
  class_mem := w.class_mem
  representatives := w.classes.map (representativeOfWitness w)
  covers_class := by
    intro q hq
    refine ⟨representativeOfWitness w q, ?_, representativeOfWitness_exact w hq⟩
    apply List.mem_map.mpr
    rcases hq with ⟨s, hs⟩
    exact ⟨q, by simpa [hs] using w.class_mem s, rfl⟩
  same_class_same_block := by
    intro s1 s2 h
    exact ObfuscationMath.Core.ControlQuotientWitness.same_class_same_block w h
  step_class_faithful := by
    intro s1 s2 h
    exact ObfuscationMath.Core.ControlQuotientWitness.same_class_same_next w h

theorem exact_cfg_recoverable_of_finite_control_recoverable
    {m : Machine} :
    finiteControlRecoverable m -> exactCfgRecoverable m := by
  intro h
  rcases h with ⟨c⟩
  let _ : DecidableEq c.Class := Classical.typeDecidableEq c.Class
  exact ⟨c, finite_control_congruence_implies_cfg_recoverable c⟩

theorem finite_control_recoverable_of_exact_cfg_recoverable
    {m : Machine} :
    exactCfgRecoverable m -> finiteControlRecoverable m := by
  intro h
  rcases h with ⟨c, _⟩
  exact ⟨c⟩

theorem exact_cfg_recoverable_iff_finite_control_recoverable
    {m : Machine} :
    exactCfgRecoverable m <-> finiteControlRecoverable m := by
  constructor
  · exact finite_control_recoverable_of_exact_cfg_recoverable
  · exact exact_cfg_recoverable_of_finite_control_recoverable

theorem finite_control_quotient_exists_of_finite_control_recoverable
    {m : Machine} :
    finiteControlRecoverable m -> finiteControlQuotientExists m := by
  intro h
  rcases h with ⟨c⟩
  exact ⟨quotientWitnessOfCongruence c⟩

theorem finite_control_recoverable_of_finite_control_quotient_exists
    {m : Machine} :
    finiteControlQuotientExists m -> finiteControlRecoverable m := by
  intro h
  rcases h with ⟨w⟩
  exact ⟨congruenceOfQuotientWitness w⟩

theorem finite_control_recoverable_iff_finite_control_quotient_exists
    {m : Machine} :
    finiteControlRecoverable m <-> finiteControlQuotientExists m := by
  constructor
  · exact finite_control_quotient_exists_of_finite_control_recoverable
  · exact finite_control_recoverable_of_finite_control_quotient_exists

theorem exact_cfg_recoverable_of_finite_control_quotient_exists
    {m : Machine} :
    finiteControlQuotientExists m -> exactCfgRecoverable m := by
  intro h
  have hrecoverable : finiteControlRecoverable m :=
    finite_control_recoverable_of_finite_control_quotient_exists h
  exact exact_cfg_recoverable_of_finite_control_recoverable hrecoverable

theorem finite_control_quotient_exists_of_exact_cfg_recoverable
    {m : Machine} :
    exactCfgRecoverable m -> finiteControlQuotientExists m := by
  intro h
  have hrecoverable : finiteControlRecoverable m :=
    finite_control_recoverable_of_exact_cfg_recoverable h
  exact finite_control_quotient_exists_of_finite_control_recoverable hrecoverable

theorem exact_cfg_recoverable_iff_finite_control_quotient_exists
    {m : Machine} :
    exactCfgRecoverable m <-> finiteControlQuotientExists m := by
  constructor
  · exact finite_control_quotient_exists_of_exact_cfg_recoverable
  · exact exact_cfg_recoverable_of_finite_control_quotient_exists

end ObfuscationMath.Theorems.ControlQuotientExistence
