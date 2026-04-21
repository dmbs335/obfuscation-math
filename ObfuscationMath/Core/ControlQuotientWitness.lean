import ObfuscationMath.Core.Machine

namespace ObfuscationMath.Core.ControlQuotientWitness

open ObfuscationMath.Core.Machine

structure FiniteControlQuotientWitness (m : Machine) where
  Class : Type
  classOf : m.ConcreteState -> Class
  classes : List Class
  class_mem : forall s, classOf s ∈ classes
  blockOf : Class -> m.Block
  block_exact : forall s, blockOf (classOf s) = m.block s
  next : Class -> Option Class
  next_exact : forall s, next (classOf s) = Option.map classOf (m.step s)

theorem class_mem_classes
    {m : Machine}
    (w : FiniteControlQuotientWitness m)
    (s : m.ConcreteState) :
    w.classOf s ∈ w.classes :=
  w.class_mem s

theorem same_class_same_block
    {m : Machine}
    (w : FiniteControlQuotientWitness m)
    {s1 s2 : m.ConcreteState} :
    w.classOf s1 = w.classOf s2 ->
      m.block s1 = m.block s2 := by
  intro h
  calc
    m.block s1 = w.blockOf (w.classOf s1) := (w.block_exact s1).symm
    _ = w.blockOf (w.classOf s2) := by rw [h]
    _ = m.block s2 := w.block_exact s2

theorem same_class_same_next
    {m : Machine}
    (w : FiniteControlQuotientWitness m)
    {s1 s2 : m.ConcreteState} :
    w.classOf s1 = w.classOf s2 ->
      Option.map w.classOf (m.step s1) =
        Option.map w.classOf (m.step s2) := by
  intro h
  calc
    Option.map w.classOf (m.step s1) = w.next (w.classOf s1) := (w.next_exact s1).symm
    _ = w.next (w.classOf s2) := by rw [h]
    _ = Option.map w.classOf (m.step s2) := w.next_exact s2

end ObfuscationMath.Core.ControlQuotientWitness
