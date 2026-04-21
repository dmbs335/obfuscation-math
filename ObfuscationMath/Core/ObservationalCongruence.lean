import ObfuscationMath.Core.Observation

namespace ObfuscationMath.Core.ObservationalCongruence

open ObfuscationMath.Core.Observation

structure ObservationalCongruence (m : ObservationMachine) where
  Class : Type
  classOf : m.ConcreteState -> Class
  classes : List Class
  class_mem : forall s, List.Mem (classOf s) classes
  representatives : List m.ConcreteState
  covers_class :
    forall q : Class,
      (Exists fun s => classOf s = q) ->
      Exists fun s => List.Mem s representatives /\ classOf s = q
  same_class_same_anchor :
    forall {s1 s2},
      classOf s1 = classOf s2 ->
      m.anchor s1 = m.anchor s2
  observe_class_faithful :
    forall {s1 s2},
      classOf s1 = classOf s2 ->
      forall edge,
        List.Mem edge ((m.observe s1).map fun observation => (observation.1, classOf observation.2)) <->
          List.Mem edge ((m.observe s2).map fun observation => (observation.1, classOf observation.2))

theorem class_mem_classes {m : ObservationMachine} (c : ObservationalCongruence m)
    (s : m.ConcreteState) : List.Mem (c.classOf s) c.classes :=
  c.class_mem s

def initialClass {m : ObservationMachine} (c : ObservationalCongruence m) : c.Class :=
  c.classOf m.initial

def projectedObserve {m : ObservationMachine} (c : ObservationalCongruence m)
    (s : m.ConcreteState) : List (Prod m.Visible c.Class) :=
  (m.observe s).map fun observation => (observation.1, c.classOf observation.2)

def findRepresentativeAux {m : ObservationMachine} (c : ObservationalCongruence m)
    [DecidableEq c.Class] (q : c.Class) :
    List m.ConcreteState -> Option m.ConcreteState
  | [] => none
  | s :: rest =>
      if c.classOf s = q then
        some s
      else
        findRepresentativeAux c q rest

def findRepresentative? {m : ObservationMachine} (c : ObservationalCongruence m)
    [DecidableEq c.Class] (q : c.Class) : Option m.ConcreteState :=
  findRepresentativeAux c q c.representatives

theorem findRepresentativeAux_sound
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    (q : c.Class)
    (reps : List m.ConcreteState)
    (s : m.ConcreteState) :
    findRepresentativeAux c q reps = some s ->
    c.classOf s = q := by
  induction reps with
  | nil =>
      intro h
      simp [findRepresentativeAux] at h
  | cons current rest ih =>
      intro h
      by_cases hcurrent : c.classOf current = q
      · simp [findRepresentativeAux, hcurrent] at h
        cases h
        exact hcurrent
      · simp [findRepresentativeAux, hcurrent] at h
        exact ih h

theorem findRepresentativeAux_complete
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    (q : c.Class)
    (reps : List m.ConcreteState) :
    (Exists fun s => List.Mem s reps /\ c.classOf s = q) ->
    Exists fun r => findRepresentativeAux c q reps = some r /\ c.classOf r = q := by
  induction reps with
  | nil =>
      intro h
      rcases h with ⟨s, hs, _⟩
      cases hs
  | cons current rest ih =>
      intro h
      rcases h with ⟨s, hs, hclass⟩
      have hs' : s = current \/ List.Mem s rest := List.mem_cons.mp hs
      cases hs' with
      | inl hsCurrent =>
          cases hsCurrent
          by_cases hcurrent : c.classOf current = q
          · exact ⟨current, by simp [findRepresentativeAux, hcurrent, hcurrent]⟩
          · contradiction
      | inr hsRest =>
          by_cases hcurrent : c.classOf current = q
          · exact ⟨current, by simp [findRepresentativeAux, hcurrent, hcurrent]⟩
          · rcases ih ⟨s, hsRest, hclass⟩ with ⟨r, hrfind, hrclass⟩
            exact ⟨r, by simp [findRepresentativeAux, hcurrent, hrfind, hrclass]⟩

theorem findRepresentative_complete
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    (q : c.Class)
    (hq : Exists fun s => c.classOf s = q) :
    Exists fun r => findRepresentative? c q = some r /\ c.classOf r = q := by
  rcases c.covers_class q hq with ⟨s, hs, hclass⟩
  simpa [findRepresentative?] using
    findRepresentativeAux_complete c q c.representatives ⟨s, hs, hclass⟩

theorem findRepresentative_sound
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    (q : c.Class)
    (s : m.ConcreteState) :
    findRepresentative? c q = some s ->
    c.classOf s = q := by
  simpa [findRepresentative?] using
    findRepresentativeAux_sound c q c.representatives s

def semanticObservableEdge {m : ObservationMachine} (c : ObservationalCongruence m)
    (src : c.Class) (act : m.Visible) (dst : c.Class) : Prop :=
  Exists fun s =>
    c.classOf s = src /\ List.Mem (act, dst) (projectedObserve c s)

def recoveredObservableSuccessors {m : ObservationMachine} (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    (src : c.Class) : List (Prod m.Visible c.Class) :=
  match findRepresentative? c src with
  | none => []
  | some s => projectedObserve c s

theorem recovered_observable_successors_sound
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    {src : c.Class}
    {act : m.Visible}
    {dst : c.Class} :
    List.Mem (act, dst) (recoveredObservableSuccessors c src) ->
    semanticObservableEdge c src act dst := by
  intro h
  unfold recoveredObservableSuccessors at h
  cases hfind : findRepresentative? c src with
  | none =>
      have hnil : List.Mem (act, dst) [] := by
        simpa [hfind] using h
      cases hnil
  | some s =>
      have hsrc : c.classOf s = src := findRepresentative_sound c src s hfind
      have hmem : List.Mem (act, dst) (projectedObserve c s) := by
        simpa [hfind] using h
      exact ⟨s, hsrc, hmem⟩

theorem recovered_observable_successors_complete
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    {src : c.Class}
    {act : m.Visible}
    {dst : c.Class} :
    semanticObservableEdge c src act dst ->
    List.Mem (act, dst) (recoveredObservableSuccessors c src) := by
  intro h
  rcases h with ⟨s, hsrc, hedge⟩
  rcases findRepresentative_complete c src ⟨s, hsrc⟩ with ⟨r, hfind, hrclass⟩
  have hsame : c.classOf r = c.classOf s := by
    exact hrclass.trans hsrc.symm
  have hrep : List.Mem (act, dst) (projectedObserve c r) := by
    exact (c.observe_class_faithful hsame (act, dst)).2 hedge
  unfold recoveredObservableSuccessors
  rw [hfind]
  exact hrep

theorem recovered_observable_successors_exact
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    (src : c.Class)
    (act : m.Visible)
    (dst : c.Class) :
    List.Mem (act, dst) (recoveredObservableSuccessors c src) <->
      semanticObservableEdge c src act dst := by
  constructor
  · exact recovered_observable_successors_sound c
  · exact recovered_observable_successors_complete c

def recoveredObservableGraph {m : ObservationMachine} (c : ObservationalCongruence m)
    [DecidableEq c.Class] : ObservableGraph c.Class m.Visible :=
  c.classes.bind fun src =>
    (recoveredObservableSuccessors c src).map fun edge => (src, edge)

theorem recovered_observable_graph_exact
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible]
    (src : c.Class)
    (act : m.Visible)
    (dst : c.Class) :
    observableGraphHasEdge (recoveredObservableGraph c) src act dst <->
      semanticObservableEdge c src act dst := by
  constructor
  · intro h
    rw [observableGraphHasEdge] at h
    rcases List.mem_bind.mp h with ⟨src', _, hedge⟩
    rcases List.mem_map.mp hedge with ⟨edge, hedgeMem, hedgeEq⟩
    cases hedgeEq
    exact recovered_observable_successors_sound c hedgeMem
  · intro h
    have hsrc_mem : List.Mem src c.classes := by
      rcases h with ⟨s, hs, _⟩
      simpa [hs] using class_mem_classes c s
    have hedge_mem : List.Mem (act, dst) (recoveredObservableSuccessors c src) :=
      recovered_observable_successors_complete c h
    rw [observableGraphHasEdge]
    apply List.mem_bind.mpr
    refine ⟨src, hsrc_mem, ?_⟩
    apply List.mem_map.mpr
    exact ⟨(act, dst), hedge_mem, rfl⟩

end ObfuscationMath.Core.ObservationalCongruence
