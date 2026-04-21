import ObfuscationMath.Core.Observation

namespace ObfuscationMath.Core.ObservableQuotient

open ObfuscationMath.Core.Observation

def graphSuccessors [DecidableEq alpha] [DecidableEq vis] :
    ObservableGraph alpha vis -> alpha -> List (Prod vis alpha)
  | [], _ => []
  | (src', (act, dst)) :: rest, src =>
      if src' = src then
        (act, dst) :: graphSuccessors rest src
      else
        graphSuccessors rest src

theorem mem_graphSuccessors_iff
    [DecidableEq alpha]
    [DecidableEq vis]
    (g : ObservableGraph alpha vis)
    (src : alpha)
    (act : vis)
    (dst : alpha) :
    List.Mem (act, dst) (graphSuccessors g src) <->
      observableGraphHasEdge g src act dst := by
  induction g with
  | nil =>
      constructor
      · intro h
        cases h
      · intro h
        cases h
  | cons edge rest ih =>
      rcases edge with ⟨src', pair⟩
      rcases pair with ⟨act', dst'⟩
      by_cases hsrc : src' = src
      · cases hsrc
        have hmain :
            List.Mem (act, dst) ((act', dst') :: graphSuccessors rest src) <->
              List.Mem (src, (act, dst)) ((src, (act', dst')) :: rest) := by
          constructor
          · intro h
            have h' : ((act, dst) = (act', dst')) \/ List.Mem (act, dst) (graphSuccessors rest src) :=
              List.mem_cons.mp h
            cases h' with
            | inl hEq =>
                cases hEq
                exact List.mem_cons_self _ _
            | inr htail =>
                exact List.mem_cons_of_mem _ (ih.1 htail)
          · intro h
            have h' :
                ((src, (act, dst)) = (src, (act', dst'))) \/ List.Mem (src, (act, dst)) rest :=
              List.mem_cons.mp h
            cases h' with
            | inl hEq =>
                cases hEq
                exact List.mem_cons_self _ _
            | inr htail =>
                exact List.mem_cons_of_mem _ (ih.2 htail)
        simpa [graphSuccessors, observableGraphHasEdge] using hmain
      · have hmain :
            List.Mem (act, dst) (graphSuccessors rest src) <->
              List.Mem (src, (act, dst)) ((src', (act', dst')) :: rest) := by
          constructor
          · intro h
            exact List.mem_cons_of_mem _ (ih.1 h)
          · intro h
            have h' :
                ((src, (act, dst)) = (src', (act', dst'))) \/ List.Mem (src, (act, dst)) rest :=
              List.mem_cons.mp h
            cases h' with
            | inl hEq =>
                have : src' = src := by
                  cases hEq
                  rfl
                exact False.elim (hsrc this)
            | inr htail =>
                exact ih.2 htail
        simpa [graphSuccessors, observableGraphHasEdge, hsrc] using hmain

structure ObservableGraphQuotient
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (g : ObservableGraph alpha vis) where
  Class : Type
  classOf : alpha -> Class
  classes : List Class
  class_mem : forall s, List.Mem (classOf s) classes
  representatives : List alpha
  covers_class :
    forall q : Class,
      (Exists fun s => classOf s = q) ->
      Exists fun s => List.Mem s representatives /\ classOf s = q
  edge_class_faithful :
    forall {s1 s2},
      classOf s1 = classOf s2 ->
      forall edge,
        List.Mem edge ((graphSuccessors g s1).map fun observation => (observation.1, classOf observation.2)) <->
          List.Mem edge ((graphSuccessors g s2).map fun observation => (observation.1, classOf observation.2))

def projectedSuccessors
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    (s : alpha) : List (Prod vis q.Class) :=
  (graphSuccessors g s).map fun observation => (observation.1, q.classOf observation.2)

theorem mem_projectedSuccessors_iff
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    (s : alpha)
    (act : vis)
    (dst : q.Class) :
    List.Mem (act, dst) (projectedSuccessors q s) <->
      Exists fun t =>
        observableGraphHasEdge g s act t /\ q.classOf t = dst := by
  unfold projectedSuccessors
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨edge, hedge, hpair⟩
    rcases edge with ⟨act', dst'⟩
    cases hpair
    exact ⟨dst', (mem_graphSuccessors_iff g s act' dst').1 hedge, rfl⟩
  · intro h
    rcases h with ⟨t, hedge, hclass⟩
    apply List.mem_map.mpr
    refine ⟨(act, t), ?_, ?_⟩
    · exact (mem_graphSuccessors_iff g s act t).2 hedge
    · cases hclass
      rfl

def class_mem_classes
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    (s : alpha) : List.Mem (q.classOf s) q.classes :=
  q.class_mem s

def findRepresentativeAux
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    (cls : q.Class) :
    List alpha -> Option alpha
  | [] => none
  | s :: rest =>
      if q.classOf s = cls then
        some s
      else
        findRepresentativeAux q cls rest

def findRepresentative?
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    (cls : q.Class) : Option alpha :=
  findRepresentativeAux q cls q.representatives

theorem findRepresentativeAux_sound
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    (cls : q.Class)
    (reps : List alpha)
    (s : alpha) :
    findRepresentativeAux q cls reps = some s ->
    q.classOf s = cls := by
  induction reps with
  | nil =>
      intro h
      simp [findRepresentativeAux] at h
  | cons current rest ih =>
      intro h
      by_cases hcurrent : q.classOf current = cls
      · simp [findRepresentativeAux, hcurrent] at h
        cases h
        exact hcurrent
      · simp [findRepresentativeAux, hcurrent] at h
        exact ih h

theorem findRepresentativeAux_complete
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    (cls : q.Class)
    (reps : List alpha) :
    (Exists fun s => List.Mem s reps /\ q.classOf s = cls) ->
    Exists fun r => findRepresentativeAux q cls reps = some r /\ q.classOf r = cls := by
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
          by_cases hcurrent : q.classOf current = cls
          · exact ⟨current, by simp [findRepresentativeAux, hcurrent, hcurrent]⟩
          · contradiction
      | inr hsRest =>
          by_cases hcurrent : q.classOf current = cls
          · exact ⟨current, by simp [findRepresentativeAux, hcurrent, hcurrent]⟩
          · rcases ih ⟨s, hsRest, hclass⟩ with ⟨r, hrfind, hrclass⟩
            exact ⟨r, by simp [findRepresentativeAux, hcurrent, hrfind, hrclass]⟩

theorem findRepresentative_complete
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    (cls : q.Class)
    (hcls : Exists fun s => q.classOf s = cls) :
    Exists fun r => findRepresentative? q cls = some r /\ q.classOf r = cls := by
  rcases q.covers_class cls hcls with ⟨s, hs, hclass⟩
  simpa [findRepresentative?] using
    findRepresentativeAux_complete q cls q.representatives ⟨s, hs, hclass⟩

theorem findRepresentative_sound
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    (cls : q.Class)
    (s : alpha) :
    findRepresentative? q cls = some s ->
    q.classOf s = cls := by
  simpa [findRepresentative?] using
    findRepresentativeAux_sound q cls q.representatives s

def semanticQuotientEdge
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    (src : q.Class)
    (act : vis)
    (dst : q.Class) : Prop :=
  Exists fun s =>
    Exists fun t =>
      q.classOf s = src /\
        observableGraphHasEdge g s act t /\
        q.classOf t = dst

def quotientSuccessors
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    (src : q.Class) : List (Prod vis q.Class) :=
  match findRepresentative? q src with
  | none => []
  | some s => projectedSuccessors q s

theorem quotient_successors_sound
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    {src : q.Class}
    {act : vis}
    {dst : q.Class} :
    List.Mem (act, dst) (quotientSuccessors q src) ->
    semanticQuotientEdge q src act dst := by
  intro h
  unfold quotientSuccessors at h
  cases hfind : findRepresentative? q src with
  | none =>
      have hnil : List.Mem (act, dst) [] := by
        simpa [hfind] using h
      cases hnil
  | some s =>
      have hsrc : q.classOf s = src := findRepresentative_sound q src s hfind
      rcases (mem_projectedSuccessors_iff q s act dst).1 (by simpa [hfind] using h) with ⟨t, hedge, hdst⟩
      exact ⟨s, t, hsrc, hedge, hdst⟩

theorem quotient_successors_complete
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    {src : q.Class}
    {act : vis}
    {dst : q.Class} :
    semanticQuotientEdge q src act dst ->
    List.Mem (act, dst) (quotientSuccessors q src) := by
  intro h
  rcases h with ⟨s, t, hsrc, hedge, hdst⟩
  rcases findRepresentative_complete q src ⟨s, hsrc⟩ with ⟨r, hfind, hrclass⟩
  have hsame : q.classOf r = q.classOf s := by
    exact hrclass.trans hsrc.symm
  have hmemS : List.Mem (act, dst) (projectedSuccessors q s) := by
    exact (mem_projectedSuccessors_iff q s act dst).2 ⟨t, hedge, hdst⟩
  have hmemR : List.Mem (act, dst) (projectedSuccessors q r) := by
    exact (q.edge_class_faithful hsame (act, dst)).2 hmemS
  unfold quotientSuccessors
  rw [hfind]
  exact hmemR

theorem quotient_successors_exact
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    (src : q.Class)
    (act : vis)
    (dst : q.Class) :
    List.Mem (act, dst) (quotientSuccessors q src) <->
      semanticQuotientEdge q src act dst := by
  constructor
  · exact quotient_successors_sound q
  · exact quotient_successors_complete q

def quotientGraph
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class] : ObservableGraph q.Class vis :=
  q.classes.bind fun src =>
    (quotientSuccessors q src).map fun edge => (src, edge)

theorem quotient_graph_exact
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    (src : q.Class)
    (act : vis)
    (dst : q.Class) :
    observableGraphHasEdge (quotientGraph q) src act dst <->
      semanticQuotientEdge q src act dst := by
  constructor
  · intro h
    rw [observableGraphHasEdge] at h
    rcases List.mem_bind.mp h with ⟨src', _, hedge⟩
    rcases List.mem_map.mp hedge with ⟨edge, hedgeMem, hedgeEq⟩
    cases hedgeEq
    exact quotient_successors_sound q hedgeMem
  · intro h
    have hsrc_mem : List.Mem src q.classes := by
      rcases h with ⟨s, _, hs, _, _⟩
      simpa [hs] using class_mem_classes q s
    have hedge_mem : List.Mem (act, dst) (quotientSuccessors q src) :=
      quotient_successors_complete q h
    rw [observableGraphHasEdge]
    apply List.mem_bind.mpr
    refine ⟨src, hsrc_mem, ?_⟩
    apply List.mem_map.mpr
    exact ⟨(act, dst), hedge_mem, rfl⟩

end ObfuscationMath.Core.ObservableQuotient
