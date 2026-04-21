import ObfuscationMath.Core.WeakObservation

namespace ObfuscationMath.Core.ObservationClassifier

open ObfuscationMath.Core.CFG
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.WeakObservation

abbrev RawEdge (raw state : Type) := Prod raw state

structure ClassifiedStepMachine where
  ConcreteState : Type
  Raw : Type
  Visible : Type
  SemanticState : Type
  initial : ConcreteState
  step : ConcreteState -> List (RawEdge Raw ConcreteState)
  classify : ConcreteState -> Raw -> ConcreteState -> Option Visible
  project : ConcreteState -> SemanticState
  semanticStates : List SemanticState
  semantic_state_mem : forall s, List.Mem (project s) semanticStates
  states : List ConcreteState
  state_mem : forall s, List.Mem s states

theorem semantic_state_mem_states {m : ClassifiedStepMachine} (s : m.ConcreteState) :
    List.Mem (m.project s) m.semanticStates :=
  m.semantic_state_mem s

theorem state_mem_states {m : ClassifiedStepMachine} (s : m.ConcreteState) :
    List.Mem s m.states :=
  m.state_mem s

private theorem insertUnique_preserves_all
    {alpha : Type}
    [DecidableEq alpha]
    {P : alpha -> Prop}
    {x : alpha}
    {xs : List alpha}
    (hx : P x)
    (hxs : forall y, List.Mem y xs -> P y) :
    forall y, List.Mem y (insertUnique x xs) -> P y := by
  intro y hy
  unfold insertUnique at hy
  split at hy
  · exact hxs y hy
  · have hy' : y = x \/ List.Mem y xs := List.mem_cons.mp hy
    rcases hy' with rfl | hy
    · exact hx
    · exact hxs y hy

private theorem unionUnique_preserves_all
    {alpha : Type}
    [DecidableEq alpha]
    {P : alpha -> Prop}
    {xs ys : List alpha} :
    (forall z, List.Mem z xs -> P z) ->
    (forall z, List.Mem z ys -> P z) ->
    forall z, List.Mem z (unionUnique xs ys) -> P z := by
  intro hxs hys
  revert xs hxs hys
  induction ys with
  | nil =>
      intro xs hxs _ z hz
      unfold unionUnique at hz
      simpa using hxs z hz
  | cons y ys ih =>
      intro xs hxs hys z hz
      unfold unionUnique at hz
      have hinsert :
          forall w, List.Mem w (insertUnique y xs) -> P w :=
        insertUnique_preserves_all
          (hx := hys y (List.mem_cons_self _ _))
          (hxs := hxs)
      have hysTail : forall w, List.Mem w ys -> P w := by
        intro w hw
        exact hys w (List.mem_cons_of_mem _ hw)
      exact ih (xs := insertUnique y xs) hinsert hysTail z hz

private theorem explore_preserves_all
    {alpha : Type}
    [DecidableEq alpha]
    {P : alpha -> Prop}
    (succ : alpha -> List alpha)
    (hsucc : forall {x y}, P x -> List.Mem y (succ x) -> P y)
    (fuel : Nat) :
    forall {frontier visited : List alpha},
      (forall x, List.Mem x frontier -> P x) ->
      (forall x, List.Mem x visited -> P x) ->
      forall x, List.Mem x (explore succ fuel frontier visited) -> P x := by
  induction fuel with
  | zero =>
      intro frontier visited hfrontier hvisited x hx
      exact
        unionUnique_preserves_all
          (xs := visited)
          (ys := frontier)
          hvisited
          hfrontier
          x
          (by simpa [explore] using hx)
  | succ fuel ih =>
      intro frontier visited hfrontier hvisited x hx
      dsimp [explore] at hx
      let visited' := unionUnique visited frontier
      let next := frontier.bind succ
      let frontier' := next.filter fun y => y ∉ visited'
      have hvisited' : forall y, List.Mem y visited' -> P y :=
        unionUnique_preserves_all (xs := visited) (ys := frontier) hvisited hfrontier
      have hnext : forall y, List.Mem y next -> P y := by
        intro y hy
        rcases List.mem_bind.mp hy with ⟨mid, hmid, hsuccMem⟩
        exact hsucc (hfrontier mid hmid) hsuccMem
      have hfrontier' : forall y, List.Mem y frontier' -> P y := by
        intro y hy
        exact hnext y (List.mem_filter.mp hy).1
      exact ih (frontier := frontier') (visited := visited') hfrontier' hvisited' x hx

def classifiedStep {m : ClassifiedStepMachine} :
    m.ConcreteState -> List (WeakEdge m.Visible m.ConcreteState)
  | s => (m.step s).map fun edge => (m.classify s edge.1 edge.2, edge.2)

def toWeakStepMachine {m : ClassifiedStepMachine} : WeakStepMachine where
  ConcreteState := m.ConcreteState
  Visible := m.Visible
  Anchor := m.SemanticState
  initial := m.initial
  step := classifiedStep (m := m)
  anchor := m.project
  anchors := m.semanticStates
  anchor_mem := m.semantic_state_mem
  states := m.states
  state_mem := m.state_mem

private theorem classifiedTauSuccessors_eq
    {m : ClassifiedStepMachine}
    (src : m.ConcreteState)
    (edges : List (RawEdge m.Raw m.ConcreteState)) :
    List.filterMap
        (fun edge : WeakEdge m.Visible m.ConcreteState =>
          match edge.1 with
          | none => some edge.2
          | some _ => none)
        (edges.map fun edge => (m.classify src edge.1 edge.2, edge.2)) =
      edges.filterMap fun edge =>
        match m.classify src edge.1 edge.2 with
        | none => some edge.2
        | some _ => none := by
  induction edges with
  | nil =>
      rfl
  | cons edge rest ih =>
      rcases edge with ⟨raw, dst⟩
      cases hclass : m.classify src raw dst with
      | none =>
          simp [List.filterMap, hclass, ih]
      | some act =>
          simp [List.filterMap, hclass, ih]

theorem tauSuccessors_toWeakStepMachine_eq
    {m : ClassifiedStepMachine}
    (src : m.ConcreteState) :
    tauSuccessors (m := toWeakStepMachine (m := m)) src =
      (m.step src).filterMap fun edge =>
        match m.classify src edge.1 edge.2 with
        | none => some edge.2
        | some _ => none := by
  unfold tauSuccessors toWeakStepMachine
  dsimp [classifiedStep]
  induction m.step src with
  | nil =>
      rfl
  | cons edge rest ih =>
      rcases edge with ⟨raw, dst⟩
      cases hclass : m.classify src raw dst with
      | none =>
          simp [List.filterMap, hclass, ih]
      | some act =>
          simp [List.filterMap, hclass, ih]

def projectedWeakObserve {m : ClassifiedStepMachine} [DecidableEq m.ConcreteState]
    (s : m.ConcreteState) : List (Prod m.Visible m.SemanticState) :=
  let wm := toWeakStepMachine (m := m)
  let pres := tauClosure (m := wm) [s]
  pres.bind fun mid =>
    (m.step mid).bind fun edge =>
      match m.classify mid edge.1 edge.2 with
      | none => []
      | some act =>
          (tauClosure (m := wm) [edge.2]).map fun post => (act, m.project post)

theorem tau_closure_preserves_projection_of_tau_step_stutter
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    (hlocal :
      forall {src : m.ConcreteState} {raw : m.Raw} {dst : m.ConcreteState},
        List.Mem (raw, dst) (m.step src) ->
        m.classify src raw dst = none ->
        m.project dst = m.project src)
    {src mid : m.ConcreteState} :
    List.Mem mid (tauClosure (m := toWeakStepMachine (m := m)) [src]) ->
      m.project mid = m.project src := by
  intro hmid
  have htauSucc :
      forall {s : m.ConcreteState} {dst : m.ConcreteState},
        List.Mem dst (tauSuccessors (m := toWeakStepMachine (m := m)) s) ->
        m.project dst = m.project s := by
    intro s dst hdst
    rw [tauSuccessors_toWeakStepMachine_eq (m := m) s] at hdst
    rcases List.mem_filterMap.mp hdst with ⟨rawEdge, hrawMem, hmap⟩
    rcases rawEdge with ⟨raw, mid⟩
    cases hclass : m.classify s raw mid with
    | none =>
        simp [hclass] at hmap
        cases hmap
        exact hlocal hrawMem hclass
    | some act =>
        simp [hclass] at hmap
  unfold tauClosure at hmid
  have hsucc :
      forall {x y : m.ConcreteState},
        m.project x = m.project src ->
        List.Mem y (tauSuccessors (m := toWeakStepMachine (m := m)) x) ->
        m.project y = m.project src := by
    intro x y hx hy
    exact (htauSucc hy).trans hx
  have hfrontier :
      forall x : m.ConcreteState,
        List.Mem x [src] -> m.project x = m.project src := by
    intro x hx
    have hEq : x = src := List.mem_singleton.mp hx
    cases hEq
    rfl
  have hvisited :
      forall x : m.ConcreteState,
        List.Mem x ([] : List m.ConcreteState) -> m.project x = m.project src := by
    intro x hx
    exact False.elim (List.not_mem_nil x hx)
  exact
    explore_preserves_all
      (succ := tauSuccessors (m := toWeakStepMachine (m := m)))
      (P := fun s => m.project s = m.project src)
      hsucc
      (fuel := m.states.length)
      (frontier := [src])
      (visited := [])
      hfrontier
      hvisited
      mid
      hmid

structure ObservationPolicy (m : ClassifiedStepMachine)
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState] where
  semanticGraph : ObservableGraph m.SemanticState m.Visible
  tau_closure_preserves_projection :
    forall {src mid : m.ConcreteState},
      List.Mem mid (tauClosure (m := toWeakStepMachine (m := m)) [src]) ->
      m.project mid = m.project src
  visible_projects_to_semantic :
    forall {src : m.ConcreteState} {raw : m.Raw} {dst : m.ConcreteState} {act : m.Visible},
      List.Mem (raw, dst) (m.step src) ->
      m.classify src raw dst = some act ->
      observableGraphHasEdge semanticGraph (m.project src) act (m.project dst)
  semantic_edge_realized_after_overhead :
    forall {src : m.ConcreteState} {act : m.Visible} {q : m.SemanticState},
      observableGraphHasEdge semanticGraph (m.project src) act q ->
      Exists fun mid =>
        Exists fun raw =>
          Exists fun dst =>
            Exists fun post =>
              List.Mem mid (tauClosure (m := toWeakStepMachine (m := m)) [src]) /\
              List.Mem (raw, dst) (m.step mid) /\
              m.classify mid raw dst = some act /\
              List.Mem post (tauClosure (m := toWeakStepMachine (m := m)) [dst]) /\
              m.project post = q

structure LocalObservationPolicyBuilder (m : ClassifiedStepMachine)
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState] where
  semanticGraph : ObservableGraph m.SemanticState m.Visible
  tau_step_preserves_projection :
    forall {src : m.ConcreteState} {raw : m.Raw} {dst : m.ConcreteState},
      List.Mem (raw, dst) (m.step src) ->
      m.classify src raw dst = none ->
      m.project dst = m.project src
  visible_projects_to_semantic :
    forall {src : m.ConcreteState} {raw : m.Raw} {dst : m.ConcreteState} {act : m.Visible},
      List.Mem (raw, dst) (m.step src) ->
      m.classify src raw dst = some act ->
      observableGraphHasEdge semanticGraph (m.project src) act (m.project dst)
  semantic_edge_realized_after_overhead :
    forall {src : m.ConcreteState} {act : m.Visible} {q : m.SemanticState},
      observableGraphHasEdge semanticGraph (m.project src) act q ->
      Exists fun mid =>
        Exists fun raw =>
          Exists fun dst =>
            Exists fun post =>
              List.Mem mid (tauClosure (m := toWeakStepMachine (m := m)) [src]) /\
              List.Mem (raw, dst) (m.step mid) /\
              m.classify mid raw dst = some act /\
              List.Mem post (tauClosure (m := toWeakStepMachine (m := m)) [dst]) /\
              m.project post = q

def LocalObservationPolicyBuilder.toObservationPolicy
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState]
    (p : LocalObservationPolicyBuilder m) :
    ObservationPolicy m where
  semanticGraph := p.semanticGraph
  tau_closure_preserves_projection := by
    intro src mid hmid
    exact
      tau_closure_preserves_projection_of_tau_step_stutter
        (m := m)
        p.tau_step_preserves_projection
        hmid
  visible_projects_to_semantic := p.visible_projects_to_semantic
  semantic_edge_realized_after_overhead := p.semantic_edge_realized_after_overhead

theorem projected_weakObserve_exact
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
  constructor
  · intro h
    unfold projectedWeakObserve at h
    rcases List.mem_bind.mp h with ⟨mid, hmid, hrest⟩
    rcases List.mem_bind.mp hrest with ⟨rawEdge, hedge, hpost⟩
    rcases rawEdge with ⟨raw, dst⟩
    cases hclass : m.classify mid raw dst with
    | none =>
        simp [hclass] at hpost
    | some act' =>
        simp [hclass] at hpost
        rcases hpost with ⟨post, hpostMem, hpair⟩
        have hact : act' = act := hpair.1
        have hq : m.project post = q := hpair.2
        have hmidProj : m.project mid = m.project src :=
          p.tau_closure_preserves_projection hmid
        have hdstProj : m.project dst = m.project post := by
          symm
          exact p.tau_closure_preserves_projection hpostMem
        have hsem :
            observableGraphHasEdge p.semanticGraph
              (m.project mid) act' (m.project dst) :=
          p.visible_projects_to_semantic hedge hclass
        simpa [hmidProj, hdstProj, hact, hq] using hsem
  · intro h
    unfold projectedWeakObserve
    rcases p.semantic_edge_realized_after_overhead h with
      ⟨mid, raw, dst, post, hmid, hedge, hclass, hpost, hproj⟩
    apply List.mem_bind.mpr
    refine ⟨mid, hmid, ?_⟩
    apply List.mem_bind.mpr
    refine ⟨(raw, dst), hedge, ?_⟩
    rw [hclass]
    apply List.mem_map.mpr
    exact ⟨post, hpost, by simp [hproj]⟩

end ObfuscationMath.Core.ObservationClassifier
