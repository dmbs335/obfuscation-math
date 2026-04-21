import ObfuscationMath.Core.Machine
import ObfuscationMath.Core.CFG

namespace ObfuscationMath.Core.Congruence

open ObfuscationMath.Core.Machine
open ObfuscationMath.Core.CFG

structure ControlCongruence (m : Machine) where
  Class : Type
  classOf : m.ConcreteState -> Class
  classes : List Class
  class_mem : forall s, classOf s ∈ classes
  representatives : List m.ConcreteState
  covers_class :
    forall q : Class,
      (Exists fun s => classOf s = q) ->
      Exists fun s => s ∈ representatives ∧ classOf s = q
  same_class_same_block :
    forall {s1 s2},
      classOf s1 = classOf s2 ->
      m.block s1 = m.block s2
  step_class_faithful :
    forall {s1 s2},
      classOf s1 = classOf s2 ->
      Option.map classOf (m.step s1) =
        Option.map classOf (m.step s2)

theorem class_mem_classes {m : Machine} (c : ControlCongruence m) (s : m.ConcreteState) :
    c.classOf s ∈ c.classes :=
  c.class_mem s

def initialClass {m : Machine} (c : ControlCongruence m) : c.Class :=
  c.classOf m.initial

def findRepresentativeAux {m : Machine} (c : ControlCongruence m)
    [DecidableEq c.Class] (q : c.Class) :
    List m.ConcreteState -> Option m.ConcreteState
  | [] => none
  | s :: rest =>
      if c.classOf s = q then
        some s
      else
        findRepresentativeAux c q rest

def findRepresentative? {m : Machine} (c : ControlCongruence m)
    [DecidableEq c.Class] (q : c.Class) : Option m.ConcreteState :=
  findRepresentativeAux c q c.representatives

theorem findRepresentativeAux_sound
    {m : Machine}
    (c : ControlCongruence m)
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
    {m : Machine}
    (c : ControlCongruence m)
    [DecidableEq c.Class]
    (q : c.Class)
    (reps : List m.ConcreteState) :
    (Exists fun s => s ∈ reps ∧ c.classOf s = q) ->
    Exists fun r => findRepresentativeAux c q reps = some r ∧ c.classOf r = q := by
  induction reps with
  | nil =>
      intro h
      rcases h with ⟨s, hs, _⟩
      simp at hs
  | cons current rest ih =>
      intro h
      rcases h with ⟨s, hs, hclass⟩
      simp at hs
      cases hs with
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
    {m : Machine}
    (c : ControlCongruence m)
    [DecidableEq c.Class]
    (q : c.Class)
    (hq : Exists fun s => c.classOf s = q) :
    Exists fun r => findRepresentative? c q = some r ∧ c.classOf r = q := by
  rcases c.covers_class q hq with ⟨s, hs, hclass⟩
  simpa [findRepresentative?] using
    findRepresentativeAux_complete c q c.representatives ⟨s, hs, hclass⟩

theorem findRepresentative_sound
    {m : Machine}
    (c : ControlCongruence m)
    [DecidableEq c.Class]
    (q : c.Class)
    (s : m.ConcreteState) :
    findRepresentative? c q = some s ->
    c.classOf s = q := by
  simpa [findRepresentative?] using
    findRepresentativeAux_sound c q c.representatives s

def semanticEdge {m : Machine} (c : ControlCongruence m)
    (src dst : c.Class) : Prop :=
  Exists fun s =>
    Exists fun t =>
      c.classOf s = src ∧
      m.step s = some t ∧
      c.classOf t = dst

def recoveredSuccessors {m : Machine} (c : ControlCongruence m)
    [DecidableEq c.Class]
    (src : c.Class) : List c.Class :=
  match findRepresentative? c src with
  | none => []
  | some s =>
      match m.step s with
      | none => []
      | some t => [c.classOf t]

theorem recovered_successors_sound
    {m : Machine}
    (c : ControlCongruence m)
    [DecidableEq c.Class]
    {src dst : c.Class} :
    dst ∈ recoveredSuccessors c src ->
    semanticEdge c src dst := by
  intro h
  unfold recoveredSuccessors at h
  cases hfind : findRepresentative? c src with
  | none =>
      have : False := by
        simp [recoveredSuccessors, hfind] at h
      exact False.elim this
  | some s =>
      have hsrc : c.classOf s = src := findRepresentative_sound c src s hfind
      cases hstep : m.step s with
      | none =>
          have : False := by
            simp [recoveredSuccessors, hfind, hstep] at h
          exact False.elim this
      | some t =>
          have hsingle : dst = c.classOf t := by
            simp [recoveredSuccessors, hfind, hstep] at h
            exact h
          cases hsingle
          exact ⟨s, t, hsrc, hstep, rfl⟩

theorem recovered_successors_complete
    {m : Machine}
    (c : ControlCongruence m)
    [DecidableEq c.Class]
    {src dst : c.Class} :
    semanticEdge c src dst ->
    dst ∈ recoveredSuccessors c src := by
  intro h
  rcases h with ⟨s, t, hsrc, hstep, hdst⟩
  rcases findRepresentative_complete c src ⟨s, hsrc⟩ with ⟨r, hfind, hrclass⟩
  have hsame : c.classOf r = c.classOf s := by
    exact hrclass.trans hsrc.symm
  have hmap :
      Option.map c.classOf (m.step r) = some dst := by
    simpa [hstep, hdst] using c.step_class_faithful hsame
  unfold recoveredSuccessors
  rw [hfind]
  cases hstepR : m.step r with
  | none =>
      simp [hstepR] at hmap
  | some tr =>
      have htr : c.classOf tr = dst := by
        simpa [hstepR] using hmap
      simp [hstepR, htr]

theorem recovered_successors_exact
    {m : Machine}
    (c : ControlCongruence m)
    [DecidableEq c.Class]
    (src dst : c.Class) :
    dst ∈ recoveredSuccessors c src <-> semanticEdge c src dst := by
  constructor
  · exact recovered_successors_sound c
  · exact recovered_successors_complete c

def recoveredGraph {m : Machine} (c : ControlCongruence m)
    [DecidableEq c.Class] : Graph c.Class :=
  c.classes.bind fun src =>
    (recoveredSuccessors c src).map fun dst => (src, dst)

theorem recovered_graph_exact
    {m : Machine}
    (c : ControlCongruence m)
    [DecidableEq c.Class]
    (src dst : c.Class) :
    graphHasEdge (recoveredGraph c) src dst <-> semanticEdge c src dst := by
  constructor
  · intro h
    rw [graphHasEdge] at h
    rcases List.mem_bind.mp h with ⟨src', _, hedge⟩
    rcases List.mem_map.mp hedge with ⟨dst', hdst', hpair⟩
    cases hpair
    exact recovered_successors_sound c hdst'
  · intro h
    have hsrc_mem : src ∈ c.classes := by
      rcases h with ⟨s, _, hs, _, _⟩
      simpa [hs] using class_mem_classes c s
    have hdst_mem : dst ∈ recoveredSuccessors c src := recovered_successors_complete c h
    rw [graphHasEdge]
    apply List.mem_bind.mpr
    refine ⟨src, hsrc_mem, ?_⟩
    apply List.mem_map.mpr
    exact ⟨dst, hdst_mem, rfl⟩

end ObfuscationMath.Core.Congruence
