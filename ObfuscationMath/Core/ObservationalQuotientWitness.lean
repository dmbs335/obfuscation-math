import ObfuscationMath.Core.Observation

namespace ObfuscationMath.Core.ObservationalQuotientWitness

open ObfuscationMath.Core.Observation

structure FiniteObservationalQuotientWitness (m : ObservationMachine) where
  Class : Type
  classOf : m.ConcreteState -> Class
  classes : List Class
  class_mem : forall s, classOf s ∈ classes
  anchorOf : Class -> m.Anchor
  anchor_exact : forall s, anchorOf (classOf s) = m.anchor s
  observeOf : Class -> List (Prod m.Visible Class)
  observe_exact :
    forall s edge,
      List.Mem edge (observeOf (classOf s)) <->
        List.Mem edge ((m.observe s).map (fun observation => (observation.1, classOf observation.2)))

theorem class_mem_classes
    {m : ObservationMachine}
    (w : FiniteObservationalQuotientWitness m)
    (s : m.ConcreteState) :
    w.classOf s ∈ w.classes :=
  w.class_mem s

theorem same_class_same_anchor
    {m : ObservationMachine}
    (w : FiniteObservationalQuotientWitness m)
    {s1 s2 : m.ConcreteState} :
    w.classOf s1 = w.classOf s2 ->
      m.anchor s1 = m.anchor s2 := by
  intro h
  calc
    m.anchor s1 = w.anchorOf (w.classOf s1) := (w.anchor_exact s1).symm
    _ = w.anchorOf (w.classOf s2) := by rw [h]
    _ = m.anchor s2 := w.anchor_exact s2

theorem same_class_same_projectedObserve
    {m : ObservationMachine}
    (w : FiniteObservationalQuotientWitness m)
    {s1 s2 : m.ConcreteState} :
    w.classOf s1 = w.classOf s2 ->
      forall edge,
        List.Mem edge ((m.observe s1).map (fun observation => (observation.1, w.classOf observation.2))) <->
          List.Mem edge ((m.observe s2).map (fun observation => (observation.1, w.classOf observation.2))) := by
  intro h
  intro edge
  calc
    List.Mem edge ((m.observe s1).map (fun observation => (observation.1, w.classOf observation.2))) <->
        List.Mem edge (w.observeOf (w.classOf s1)) := by
          symm
          exact w.observe_exact s1 edge
    _ <-> List.Mem edge (w.observeOf (w.classOf s2)) := by rw [h]
    _ <-> List.Mem edge ((m.observe s2).map (fun observation => (observation.1, w.classOf observation.2))) :=
      w.observe_exact s2 edge

end ObfuscationMath.Core.ObservationalQuotientWitness
