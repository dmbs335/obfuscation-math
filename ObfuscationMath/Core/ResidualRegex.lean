import ObfuscationMath.Core.Trace

namespace ObfuscationMath.Core.ResidualRegex

open ObfuscationMath.Core.Trace

inductive ResidualRegex (alpha : Type) where
  | empty : ResidualRegex alpha
  | epsilon : ResidualRegex alpha
  | atom : alpha -> ResidualRegex alpha
  | plus : ResidualRegex alpha -> ResidualRegex alpha -> ResidualRegex alpha
  | seq : ResidualRegex alpha -> ResidualRegex alpha -> ResidualRegex alpha
  | star : ResidualRegex alpha -> ResidualRegex alpha
deriving DecidableEq, Repr

inductive RegexMatches {alpha : Type} : ResidualRegex alpha -> Trace alpha -> Prop where
  | epsilon : RegexMatches (.epsilon : ResidualRegex alpha) []
  | atom (act : alpha) : RegexMatches (.atom act : ResidualRegex alpha) [act]
  | plus_left {r s : ResidualRegex alpha} {trace : Trace alpha} :
      RegexMatches r trace -> RegexMatches (.plus r s) trace
  | plus_right {r s : ResidualRegex alpha} {trace : Trace alpha} :
      RegexMatches s trace -> RegexMatches (.plus r s) trace
  | seq {r s : ResidualRegex alpha} {xs ys : Trace alpha} :
      RegexMatches r xs -> RegexMatches s ys -> RegexMatches (.seq r s) (xs ++ ys)
  | star_nil {r : ResidualRegex alpha} :
      RegexMatches (.star r) []
  | star_append {r : ResidualRegex alpha} {xs ys : Trace alpha} :
      Not (xs = []) ->
      RegexMatches r xs ->
      RegexMatches (.star r) ys ->
      RegexMatches (.star r) (xs ++ ys)

def regexLanguage {alpha : Type} (regex : ResidualRegex alpha) (trace : Trace alpha) : Prop :=
  RegexMatches regex trace

def nullable {alpha : Type} : ResidualRegex alpha -> Bool
  | .empty => false
  | .epsilon => true
  | .atom _ => false
  | .plus r s => nullable r || nullable s
  | .seq r s => nullable r && nullable s
  | .star _ => true

def regexDerivative {alpha : Type} [DecidableEq alpha] :
    ResidualRegex alpha -> alpha -> ResidualRegex alpha
  | .empty, _ => .empty
  | .epsilon, _ => .empty
  | .atom act, input => if act = input then .epsilon else .empty
  | .plus r s, input => .plus (regexDerivative r input) (regexDerivative s input)
  | .seq r s, input =>
      if nullable r = true then
        .plus (.seq (regexDerivative r input) s) (regexDerivative s input)
      else
        .seq (regexDerivative r input) s
  | .star r, input => .seq (regexDerivative r input) (.star r)

def regexDerivativeTrace {alpha : Type} [DecidableEq alpha] :
    ResidualRegex alpha -> Trace alpha -> ResidualRegex alpha
  | regex, [] => regex
  | regex, act :: trace => regexDerivativeTrace (regexDerivative regex act) trace

private theorem append_eq_cons_cases
    {alpha : Type}
    (xs ys : Trace alpha)
    (act : alpha)
    (trace : Trace alpha)
    (h : xs ++ ys = act :: trace) :
    (xs = [] /\ ys = act :: trace) \/
      Exists fun tail =>
        xs = act :: tail /\ tail ++ ys = trace := by
  cases xs with
  | nil =>
      left
      simp at h
      exact ⟨rfl, h⟩
  | cons head tail =>
      right
      simp at h
      rcases h with ⟨hhead, htail⟩
      subst head
      exact ⟨tail, rfl, htail⟩

private theorem seq_matches_exists
    {alpha : Type}
    {r s : ResidualRegex alpha}
    {trace : Trace alpha}
    (h : regexLanguage (.seq r s) trace) :
    Exists fun xs =>
      Exists fun ys =>
        trace = xs ++ ys /\ regexLanguage r xs /\ regexLanguage s ys := by
  cases h with
  | seq hr hs =>
      exact ⟨_, _, rfl, hr, hs⟩

private theorem star_matches_exists
    {alpha : Type}
    {r : ResidualRegex alpha}
    {trace : Trace alpha}
    (h : regexLanguage (.star r) trace) :
    trace = [] \/
      Exists fun xs =>
        Exists fun ys =>
          xs ≠ [] /\ trace = xs ++ ys /\ regexLanguage r xs /\ regexLanguage (.star r) ys := by
  cases h with
  | star_nil =>
      exact Or.inl rfl
  | star_append hne hr hrest =>
      exact Or.inr ⟨_, _, hne, rfl, hr, hrest⟩

private theorem seq_matches_nil_inv
    {alpha : Type}
    {r s : ResidualRegex alpha}
    (h : regexLanguage (.seq r s) []) :
    regexLanguage r [] /\ regexLanguage s [] := by
  rcases seq_matches_exists h with ⟨xs, ys, htrace, hr, hs⟩
  have happend : xs ++ ys = [] := by
    simpa using htrace.symm
  rcases List.append_eq_nil.mp happend with ⟨hx, hy⟩
  subst xs
  subst ys
  exact ⟨hr, hs⟩

private theorem seq_matches_cons_cases
    {alpha : Type}
    {r s : ResidualRegex alpha}
    {act : alpha}
    {trace : Trace alpha}
    (h : regexLanguage (.seq r s) (act :: trace)) :
    (regexLanguage r [] /\ regexLanguage s (act :: trace)) \/
      Exists fun tail =>
        Exists fun ys =>
          regexLanguage r (act :: tail) /\
            regexLanguage s ys /\
            trace = tail ++ ys := by
  rcases seq_matches_exists h with ⟨xs, ys, htrace, hr, hs⟩
  have hdecomp := append_eq_cons_cases xs ys act trace htrace.symm
  cases hdecomp with
  | inl hnil =>
      rcases hnil with ⟨hx, hy⟩
      subst xs
      subst ys
      exact Or.inl ⟨hr, hs⟩
  | inr hcons =>
      rcases hcons with ⟨tail, hx, hy⟩
      subst xs
      exact Or.inr ⟨tail, ys, hr, hs, hy.symm⟩

private theorem star_matches_cons_cases
    {alpha : Type}
    {r : ResidualRegex alpha}
    {act : alpha}
    {trace : Trace alpha}
    (h : regexLanguage (.star r) (act :: trace)) :
    Exists fun tail =>
      Exists fun ys =>
        regexLanguage r (act :: tail) /\
          regexLanguage (.star r) ys /\
          trace = tail ++ ys := by
  rcases star_matches_exists h with hnil | hsplit
  · cases hnil
  · rcases hsplit with ⟨xs, ys, hne, htrace, hr, hrest⟩
    have hdecomp := append_eq_cons_cases xs ys act trace htrace.symm
    cases hdecomp with
    | inl hnil =>
        exact False.elim (hne hnil.1)
    | inr hcons =>
        rcases hcons with ⟨tail, hx, hy⟩
        subst xs
        exact ⟨tail, ys, hr, hrest, hy.symm⟩

theorem nullable_exact
    {alpha : Type}
    (regex : ResidualRegex alpha) :
    nullable regex = true <-> regexLanguage regex [] := by
  induction regex with
  | empty =>
      constructor
      · intro h
        simp [nullable] at h
      · intro h
        cases h
  | epsilon =>
      constructor
      · intro _
        exact RegexMatches.epsilon
      · intro _
        simp [nullable]
  | atom act =>
      constructor
      · intro h
        simp [nullable] at h
      · intro h
        cases h
  | plus r s ihr ihs =>
      constructor
      · intro h
        simp [nullable] at h
        cases h with
        | inl hr =>
            exact RegexMatches.plus_left (ihr.mp hr)
        | inr hs =>
            exact RegexMatches.plus_right (ihs.mp hs)
      · intro h
        cases h with
        | plus_left hr =>
            simp [nullable, ihr.mpr hr]
        | plus_right hs =>
            simp [nullable, ihs.mpr hs]
  | seq r s ihr ihs =>
      constructor
      · intro h
        have hparts : nullable r = true /\ nullable s = true := by
          simpa [nullable] using h
        exact RegexMatches.seq (ihr.mp hparts.1) (ihs.mp hparts.2)
      · intro h
        have hpair := seq_matches_nil_inv h
        simpa [nullable] using And.intro (ihr.mpr hpair.1) (ihs.mpr hpair.2)
  | star r ihr =>
      constructor
      · intro _
        exact RegexMatches.star_nil
      · intro _
        simp [nullable]

theorem regexDerivative_exact
    {alpha : Type}
    [DecidableEq alpha]
    (regex : ResidualRegex alpha)
    (act : alpha)
    (trace : Trace alpha) :
    regexLanguage (regexDerivative regex act) trace <->
      regexLanguage regex (act :: trace) := by
  induction regex generalizing trace with
  | empty =>
      constructor
      · intro h
        cases h
      · intro h
        cases h
  | epsilon =>
      constructor
      · intro h
        cases h
      · intro h
        cases h
  | atom atomAct =>
      by_cases hEq : atomAct = act
      · constructor
        · intro h
          have hEps : regexLanguage (.epsilon : ResidualRegex alpha) trace := by
            simpa [regexDerivative, hEq] using h
          cases hEps
          simpa [hEq] using (RegexMatches.atom atomAct : regexLanguage (.atom atomAct) [atomAct])
        · intro h
          cases h
          simpa [regexDerivative, hEq] using
            (RegexMatches.epsilon : regexLanguage (.epsilon : ResidualRegex alpha) [])
      · constructor
        · intro h
          have hEmpty : regexLanguage (.empty : ResidualRegex alpha) trace := by
            simpa [regexDerivative, hEq] using h
          cases hEmpty
        · intro h
          cases h
          exact False.elim (hEq rfl)
  | plus r s ihr ihs =>
      constructor
      · intro h
        cases h with
        | plus_left hr =>
            exact RegexMatches.plus_left ((ihr trace).mp hr)
        | plus_right hs =>
            exact RegexMatches.plus_right ((ihs trace).mp hs)
      · intro h
        cases h with
        | plus_left hr =>
            exact RegexMatches.plus_left ((ihr trace).mpr hr)
        | plus_right hs =>
            exact RegexMatches.plus_right ((ihs trace).mpr hs)
  | seq r s ihr ihs =>
      by_cases hnull : nullable r = true
      · constructor
        · intro h
          have hPlus :
              regexLanguage (.plus (.seq (regexDerivative r act) s) (regexDerivative s act)) trace := by
            simpa [regexDerivative, hnull] using h
          cases hPlus with
          | plus_left hleft =>
              rcases seq_matches_exists hleft with ⟨xs, ys, hxy, hdr, hs⟩
              have hr : regexLanguage r (act :: xs) := (ihr xs).mp hdr
              simpa [hxy, List.cons_append] using
                (RegexMatches.seq hr hs : regexLanguage (.seq r s) ((act :: xs) ++ ys))
          | plus_right hright =>
              have hrNil : regexLanguage r [] := (nullable_exact r).mp hnull
              have hsAct : regexLanguage s (act :: trace) := (ihs trace).mp hright
              simpa using
                (RegexMatches.seq hrNil hsAct : regexLanguage (.seq r s) ([] ++ (act :: trace)))
        · intro h
          cases seq_matches_cons_cases h with
          | inl hnil =>
              have hRes :
                  regexLanguage (.plus (.seq (regexDerivative r act) s) (regexDerivative s act)) trace :=
                RegexMatches.plus_right ((ihs trace).mpr hnil.2)
              simpa [regexDerivative, hnull] using hRes
          | inr hcons =>
              rcases hcons with ⟨tail, ys, hrAct, hs, htrace⟩
              have hdr : regexLanguage (regexDerivative r act) tail := (ihr tail).mpr hrAct
              have hRes :
                  regexLanguage (.plus (.seq (regexDerivative r act) s) (regexDerivative s act)) (tail ++ ys) :=
                RegexMatches.plus_left (RegexMatches.seq hdr hs)
              simpa [regexDerivative, hnull, htrace] using hRes
      · constructor
        · intro h
          have hSeq : regexLanguage (.seq (regexDerivative r act) s) trace := by
            simpa [regexDerivative, hnull] using h
          rcases seq_matches_exists hSeq with ⟨xs, ys, hxy, hdr, hs⟩
          have hr : regexLanguage r (act :: xs) := (ihr xs).mp hdr
          simpa [hxy, List.cons_append] using
            (RegexMatches.seq hr hs : regexLanguage (.seq r s) ((act :: xs) ++ ys))
        · intro h
          cases seq_matches_cons_cases h with
          | inl hnil =>
              exact False.elim (hnull ((nullable_exact r).mpr hnil.1))
          | inr hcons =>
              rcases hcons with ⟨tail, ys, hrAct, hs, htrace⟩
              have hdr : regexLanguage (regexDerivative r act) tail := (ihr tail).mpr hrAct
              have hRes : regexLanguage (.seq (regexDerivative r act) s) (tail ++ ys) :=
                RegexMatches.seq hdr hs
              simpa [regexDerivative, hnull, htrace] using hRes
  | star r ihr =>
      constructor
      · intro h
        have hSeq : regexLanguage (.seq (regexDerivative r act) (.star r)) trace := by
          simpa [regexDerivative] using h
        rcases seq_matches_exists hSeq with ⟨xs, ys, hxy, hdr, hrest⟩
        have hr : regexLanguage r (act :: xs) := (ihr xs).mp hdr
        simpa [hxy, List.cons_append] using
          (RegexMatches.star_append (by simp) hr hrest :
            regexLanguage (.star r) ((act :: xs) ++ ys))
      · intro h
        rcases star_matches_cons_cases h with ⟨tail, ys, hrAct, hstar, htrace⟩
        have hdr : regexLanguage (regexDerivative r act) tail := (ihr tail).mpr hrAct
        simpa [regexDerivative, htrace] using
          (RegexMatches.seq hdr hstar :
            regexLanguage (.seq (regexDerivative r act) (.star r)) (tail ++ ys))

theorem regexDerivativeTrace_exact
    {alpha : Type}
    [DecidableEq alpha]
    (regex : ResidualRegex alpha)
    (word : Trace alpha)
    (suffix : Trace alpha) :
    regexLanguage (regexDerivativeTrace regex word) suffix <->
      regexLanguage regex (word ++ suffix) := by
  induction word generalizing regex with
  | nil =>
      simp [regexDerivativeTrace]
  | cons head tail ih =>
      calc
        regexLanguage (regexDerivativeTrace regex (head :: tail)) suffix <->
            regexLanguage (regexDerivativeTrace (regexDerivative regex head) tail) suffix := by
              simp [regexDerivativeTrace]
        _ <-> regexLanguage (regexDerivative regex head) (tail ++ suffix) := by
              exact ih (regexDerivative regex head)
        _ <-> regexLanguage regex (head :: (tail ++ suffix)) := by
              exact regexDerivative_exact regex head (tail ++ suffix)
        _ <-> regexLanguage regex ((head :: tail) ++ suffix) := by
              simp [List.cons_append]

theorem regex_accepts_trace_iff_nullable_derivativeTrace
    {alpha : Type}
    [DecidableEq alpha]
    (regex : ResidualRegex alpha)
    (trace : Trace alpha) :
    regexLanguage regex trace <->
      nullable (regexDerivativeTrace regex trace) = true := by
  calc
    regexLanguage regex trace <->
      regexLanguage (regexDerivativeTrace regex trace) [] := by
        simpa [List.append_nil] using (regexDerivativeTrace_exact regex trace []).symm
    _ <-> nullable (regexDerivativeTrace regex trace) = true := by
        exact (nullable_exact (regexDerivativeTrace regex trace)).symm

end ObfuscationMath.Core.ResidualRegex
