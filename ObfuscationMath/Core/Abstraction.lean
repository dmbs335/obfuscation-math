import ObfuscationMath.Core.Machine
import ObfuscationMath.Core.ControlState
import ObfuscationMath.Core.CFG

namespace ObfuscationMath.Core.Abstraction

open ObfuscationMath.Core.Machine
open ObfuscationMath.Core.ControlState
open ObfuscationMath.Core.CFG

def control {m : Machine} {AbstractState : Type}
    (abstract : m.ConcreteState -> AbstractState) (s : m.ConcreteState) :
    ControlState m.Block AbstractState :=
  { block := m.block s, abstract := abstract s }

structure Abstraction (m : Machine) where
  AbstractState : Type
  abstract : m.ConcreteState -> AbstractState
  abstractStates : List AbstractState
  abstract_mem : forall s, abstract s ∈ abstractStates
  representatives : List m.ConcreteState
  covers_control :
    forall c : ControlState m.Block AbstractState,
      (Exists fun s => control abstract s = c) ->
      Exists fun s => s ∈ representatives ∧ control abstract s = c
  control_faithful :
    forall {s1 s2},
      control abstract s1 = control abstract s2 ->
      Option.map (control abstract) (m.step s1) =
        Option.map (control abstract) (m.step s2)

def controlStates {m : Machine} (a : Abstraction m) :
    List (ControlState m.Block a.AbstractState) :=
  allControlStates m.blocks a.abstractStates

def initialControl {m : Machine} (a : Abstraction m) :
    ControlState m.Block a.AbstractState :=
  control a.abstract m.initial

theorem control_mem_controlStates {m : Machine} (a : Abstraction m) (s : m.ConcreteState) :
    control a.abstract s ∈ controlStates a := by
  apply mem_allControlStates
  exact m.block_mem s
  exact a.abstract_mem s

def findRepresentativeAux {m : Machine} (a : Abstraction m)
    [DecidableEq m.Block] [DecidableEq a.AbstractState]
    (c : ControlState m.Block a.AbstractState) :
    List m.ConcreteState -> Option m.ConcreteState
  | [] => none
  | s :: rest =>
      if control a.abstract s = c then
        some s
      else
        findRepresentativeAux a c rest

def findRepresentative? {m : Machine} (a : Abstraction m)
    [DecidableEq m.Block] [DecidableEq a.AbstractState]
    (c : ControlState m.Block a.AbstractState) : Option m.ConcreteState :=
  findRepresentativeAux a c a.representatives

theorem findRepresentativeAux_sound
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState]
    (c : ControlState m.Block a.AbstractState)
    (reps : List m.ConcreteState)
    (s : m.ConcreteState) :
    findRepresentativeAux a c reps = some s ->
    control a.abstract s = c := by
  induction reps with
  | nil =>
      intro h
      simp [findRepresentativeAux] at h
  | cons current rest ih =>
      intro h
      by_cases hcurrent : control a.abstract current = c
      · simp [findRepresentativeAux, hcurrent] at h
        cases h
        exact hcurrent
      · simp [findRepresentativeAux, hcurrent] at h
        exact ih h

theorem findRepresentativeAux_complete
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState]
    (c : ControlState m.Block a.AbstractState)
    (reps : List m.ConcreteState) :
    (Exists fun s => s ∈ reps ∧ control a.abstract s = c) ->
    Exists fun r => findRepresentativeAux a c reps = some r ∧ control a.abstract r = c := by
  induction reps with
  | nil =>
      intro h
      rcases h with ⟨s, hs, _⟩
      simp at hs
  | cons current rest ih =>
      intro h
      rcases h with ⟨s, hs, hcontrol⟩
      simp at hs
      cases hs with
      | inl hsCurrent =>
          cases hsCurrent
          by_cases hcurrent : control a.abstract current = c
          · exact ⟨current, by simp [findRepresentativeAux, hcurrent, hcurrent]⟩
          · contradiction
      | inr hsRest =>
          by_cases hcurrent : control a.abstract current = c
          · exact ⟨current, by simp [findRepresentativeAux, hcurrent, hcurrent]⟩
          · rcases ih ⟨s, hsRest, hcontrol⟩ with ⟨r, hrfind, hrcontrol⟩
            exact ⟨r, by simp [findRepresentativeAux, hcurrent, hrfind, hrcontrol]⟩

theorem findRepresentative_complete
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState]
    (c : ControlState m.Block a.AbstractState)
    (hc : Exists fun s => control a.abstract s = c) :
    Exists fun r => findRepresentative? a c = some r ∧ control a.abstract r = c := by
  rcases a.covers_control c hc with ⟨s, hs, hcontrol⟩
  simpa [findRepresentative?] using
    findRepresentativeAux_complete a c a.representatives ⟨s, hs, hcontrol⟩

theorem findRepresentative_sound
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState]
    (c : ControlState m.Block a.AbstractState)
    (s : m.ConcreteState) :
    findRepresentative? a c = some s ->
    control a.abstract s = c := by
  simpa [findRepresentative?] using
    findRepresentativeAux_sound a c a.representatives s

def semanticEdge {m : Machine} (a : Abstraction m)
    (src dst : ControlState m.Block a.AbstractState) : Prop :=
  Exists fun s =>
    Exists fun t =>
      control a.abstract s = src ∧
      m.step s = some t ∧
      control a.abstract t = dst

def recoveredSuccessors {m : Machine} (a : Abstraction m)
    [DecidableEq m.Block] [DecidableEq a.AbstractState]
    (src : ControlState m.Block a.AbstractState) :
    List (ControlState m.Block a.AbstractState) :=
  match findRepresentative? a src with
  | none => []
  | some s =>
      match m.step s with
      | none => []
      | some t => [control a.abstract t]

theorem recovered_successors_sound
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState]
    {src dst : ControlState m.Block a.AbstractState} :
    dst ∈ recoveredSuccessors a src ->
    semanticEdge a src dst := by
  intro h
  unfold recoveredSuccessors at h
  cases hfind : findRepresentative? a src with
  | none =>
      have : False := by
        simp [recoveredSuccessors, hfind] at h
      exact False.elim this
  | some s =>
      have hsrc : control a.abstract s = src := findRepresentative_sound a src s hfind
      cases hstep : m.step s with
      | none =>
          have : False := by
            simp [recoveredSuccessors, hfind, hstep] at h
          exact False.elim this
      | some t =>
          have hsingleton : dst = control a.abstract t := by
            simp [recoveredSuccessors, hfind, hstep] at h
            exact h
          cases hsingleton
          exact ⟨s, t, hsrc, hstep, rfl⟩

theorem recovered_successors_complete
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState]
    {src dst : ControlState m.Block a.AbstractState} :
    semanticEdge a src dst ->
    dst ∈ recoveredSuccessors a src := by
  intro h
  rcases h with ⟨s, t, hsrc, hstep, hdst⟩
  rcases findRepresentative_complete a src ⟨s, hsrc⟩ with ⟨r, hfind, hrcontrol⟩
  have hsame : control a.abstract r = control a.abstract s := by
    exact hrcontrol.trans hsrc.symm
  have hmap :
      Option.map (control a.abstract) (m.step r) = some dst := by
    simpa [hstep, hdst] using a.control_faithful hsame
  unfold recoveredSuccessors
  rw [hfind]
  cases hstepR : m.step r with
  | none =>
      simp [hstepR] at hmap
  | some tr =>
      have htr : control a.abstract tr = dst := by
        simpa [hstepR] using hmap
      simp [hstepR, htr]

theorem recovered_successors_exact
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState]
    (src dst : ControlState m.Block a.AbstractState) :
    dst ∈ recoveredSuccessors a src <-> semanticEdge a src dst := by
  constructor
  · exact recovered_successors_sound a
  · exact recovered_successors_complete a

theorem recovered_successor_mem_controlStates
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState]
    {src dst : ControlState m.Block a.AbstractState} :
    dst ∈ recoveredSuccessors a src ->
    dst ∈ controlStates a := by
  intro h
  rcases recovered_successors_sound a h with ⟨_, t, _, _, hdst⟩
  simpa [hdst] using control_mem_controlStates a t

def recoveredGraph {m : Machine} (a : Abstraction m)
    [DecidableEq m.Block] [DecidableEq a.AbstractState] :
    Graph (ControlState m.Block a.AbstractState) :=
  (controlStates a).bind fun src =>
    (recoveredSuccessors a src).map fun dst => (src, dst)

theorem recovered_graph_exact
    {m : Machine}
    (a : Abstraction m)
    [DecidableEq m.Block]
    [DecidableEq a.AbstractState]
    (src dst : ControlState m.Block a.AbstractState) :
    graphHasEdge (recoveredGraph a) src dst <-> semanticEdge a src dst := by
  constructor
  · intro h
    rw [graphHasEdge] at h
    rcases List.mem_bind.mp h with ⟨src', hsrc', hedge⟩
    rcases List.mem_map.mp hedge with ⟨dst', hdst', hpair⟩
    cases hpair
    exact recovered_successors_sound a hdst'
  · intro h
    have hsrc_mem : src ∈ controlStates a := by
      rcases h with ⟨s, _, hs, _, _⟩
      simpa [hs] using control_mem_controlStates a s
    have hdst_mem : dst ∈ recoveredSuccessors a src := recovered_successors_complete a h
    rw [graphHasEdge]
    apply List.mem_bind.mpr
    refine ⟨src, hsrc_mem, ?_⟩
    apply List.mem_map.mpr
    exact ⟨dst, hdst_mem, rfl⟩

end ObfuscationMath.Core.Abstraction
