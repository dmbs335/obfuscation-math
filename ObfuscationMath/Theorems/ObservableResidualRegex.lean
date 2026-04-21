import ObfuscationMath.Core.ResidualRegex
import ObfuscationMath.Theorems.ObservableResidualDerivative
import ObfuscationMath.Theorems.ObservableResidualMachine

namespace ObfuscationMath.Theorems.ObservableResidualRegex

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.ResidualRegex
open ObfuscationMath.Theorems.ObservableResidualDerivative
open ObfuscationMath.Theorems.ObservableResidualMachine

structure ResidualRegexPresentation
    {vis : Type}
    [DecidableEq vis]
    (m : ResidualTraceMachine vis) where
  expr : m.State -> ResidualRegex vis
  language_exact : forall s, m.language s = regexLanguage (expr s)

theorem regexPresentation_step_cover_exact
    {vis : Type}
    [DecidableEq vis]
    {m : ResidualTraceMachine vis}
    (presentation : ResidualRegexPresentation m)
    (src : m.State)
    (act : vis) :
    (fun trace => Exists fun dst : m.State =>
      m.step src act dst /\ regexLanguage (presentation.expr dst) trace) =
      regexLanguage (regexDerivative (presentation.expr src) act) := by
  funext trace
  apply propext
  calc
    (Exists fun dst : m.State =>
      m.step src act dst /\ regexLanguage (presentation.expr dst) trace) <->
      (Exists fun dst : m.State =>
        m.step src act dst /\ m.language dst trace) := by
          constructor
          · intro h
            rcases h with ⟨dst, hstep, hlang⟩
            refine ⟨dst, hstep, ?_⟩
            simpa [presentation.language_exact dst] using hlang
          · intro h
            rcases h with ⟨dst, hstep, hlang⟩
            refine ⟨dst, hstep, ?_⟩
            simpa [presentation.language_exact dst] using hlang
    _ <-> (residualDerivative (m.language src) act) trace := by
      simpa [m.derivative_exact src act]
    _ <-> m.language src (act :: trace) := by
      rfl
    _ <-> regexLanguage (presentation.expr src) (act :: trace) := by
      simpa [presentation.language_exact src]
    _ <-> regexLanguage (regexDerivative (presentation.expr src) act) trace := by
      symm
      exact regexDerivative_exact (presentation.expr src) act trace

theorem regexPresentation_accepts_iff_nullable_derivativeTrace
    {vis : Type}
    [DecidableEq vis]
    {m : ResidualTraceMachine vis}
    (presentation : ResidualRegexPresentation m)
    (src : m.State)
    (trace : Trace vis) :
    m.language src trace <->
      nullable (regexDerivativeTrace (presentation.expr src) trace) = true := by
  calc
    m.language src trace <-> regexLanguage (presentation.expr src) trace := by
      simpa [presentation.language_exact src]
    _ <-> nullable (regexDerivativeTrace (presentation.expr src) trace) = true := by
      exact regex_accepts_trace_iff_nullable_derivativeTrace (presentation.expr src) trace

private theorem bool_true_iff_true_iff_eq (b1 b2 : Bool) :
    ((b1 = true) <-> (b2 = true)) <-> b1 = b2 := by
  cases b1 <;> cases b2 <;> simp

theorem regexPresentations_trace_agree_iff_nullable_derivative_eq
    {vis : Type}
    [DecidableEq vis]
    {m1 m2 : ResidualTraceMachine vis}
    (p1 : ResidualRegexPresentation m1)
    (p2 : ResidualRegexPresentation m2)
    (s1 : m1.State)
    (s2 : m2.State)
    (trace : Trace vis) :
    (m1.language s1 trace <-> m2.language s2 trace) <->
      nullable (regexDerivativeTrace (p1.expr s1) trace) =
        nullable (regexDerivativeTrace (p2.expr s2) trace) := by
  let b1 := nullable (regexDerivativeTrace (p1.expr s1) trace)
  let b2 := nullable (regexDerivativeTrace (p2.expr s2) trace)
  have h1 : m1.language s1 trace <-> b1 = true := by
    simpa [b1] using regexPresentation_accepts_iff_nullable_derivativeTrace p1 s1 trace
  have h2 : m2.language s2 trace <-> b2 = true := by
    simpa [b2] using regexPresentation_accepts_iff_nullable_derivativeTrace p2 s2 trace
  constructor
  · intro h
    have htrue : (b1 = true) <-> (b2 = true) := by
      constructor
      · intro hb1
        have hl1 : m1.language s1 trace := h1.mpr hb1
        exact h2.mp (h.mp hl1)
      · intro hb2
        have hl2 : m2.language s2 trace := h2.mpr hb2
        exact h1.mp (h.mpr hl2)
    exact (bool_true_iff_true_iff_eq b1 b2).mp htrue
  · intro hEq
    have htrue : (b1 = true) <-> (b2 = true) :=
      (bool_true_iff_true_iff_eq b1 b2).mpr hEq
    constructor
    · intro hl1
      exact h2.mpr (htrue.mp (h1.mp hl1))
    · intro hl2
      exact h1.mpr (htrue.mpr (h2.mp hl2))

theorem regexPresentations_trace_distinguishes_iff_nullable_derivative_ne
    {vis : Type}
    [DecidableEq vis]
    {m1 m2 : ResidualTraceMachine vis}
    (p1 : ResidualRegexPresentation m1)
    (p2 : ResidualRegexPresentation m2)
    (s1 : m1.State)
    (s2 : m2.State)
    (trace : Trace vis) :
    Not (m1.language s1 trace <-> m2.language s2 trace) <->
      Not (
        nullable (regexDerivativeTrace (p1.expr s1) trace) =
          nullable (regexDerivativeTrace (p2.expr s2) trace)) := by
  constructor
  · intro h
    intro hEq
    exact h ((regexPresentations_trace_agree_iff_nullable_derivative_eq p1 p2 s1 s2 trace).mpr hEq)
  · intro h
    intro hAgree
    exact h ((regexPresentations_trace_agree_iff_nullable_derivative_eq p1 p2 s1 s2 trace).mp hAgree)

end ObfuscationMath.Theorems.ObservableResidualRegex
