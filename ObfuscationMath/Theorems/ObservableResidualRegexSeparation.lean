import ObfuscationMath.Theorems.ObfuscationAwareDiff
import ObfuscationMath.Theorems.ObservableResidualRegex

namespace ObfuscationMath.Theorems.ObservableResidualRegexSeparation

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.ResidualRegex
open ObfuscationMath.Theorems.ObfuscationAwareDiff
open ObfuscationMath.Theorems.ObservableResidualRegex
open ObfuscationMath.Theorems.ObservableResidualMachine

private theorem bool_eq_false_of_ne_true {b : Bool} (h : Not (b = true)) : b = false := by
  cases b <;> simp at h ⊢

structure ResidualRegexSeparatingWitness
    {vis : Type}
    [DecidableEq vis]
    {mLeft mRight : ResidualTraceMachine vis}
    (pLeft : ResidualRegexPresentation mLeft)
    (pRight : ResidualRegexPresentation mRight)
    (srcLeft : mLeft.State)
    (srcRight : mRight.State) where
  trace : Trace vis
  separates :
    (nullable (regexDerivativeTrace (pLeft.expr srcLeft) trace) = true /\
      nullable (regexDerivativeTrace (pRight.expr srcRight) trace) = false) \/
    (nullable (regexDerivativeTrace (pRight.expr srcRight) trace) = true /\
      nullable (regexDerivativeTrace (pLeft.expr srcLeft) trace) = false)

def recovered_distinguishing_trace_to_regex_separator
    {vis : Type}
    [DecidableEq vis]
    {mLeft mRight : ResidualTraceMachine vis}
    (pLeft : ResidualRegexPresentation mLeft)
    (pRight : ResidualRegexPresentation mRight)
    {srcLeft : mLeft.State}
    {srcRight : mRight.State}
    (w : RecoveredDistinguishingTraceWitness mLeft mRight srcLeft srcRight) :
    ResidualRegexSeparatingWitness pLeft pRight srcLeft srcRight := by
  have hLeft :=
    regexPresentation_accepts_iff_nullable_derivativeTrace pLeft srcLeft w.trace
  have hRight :=
    regexPresentation_accepts_iff_nullable_derivativeTrace pRight srcRight w.trace
  refine
    { trace := w.trace
      separates := ?_ }
  cases w.distinguishes with
  | inl hsep =>
      have hLeftTrue :
          nullable (regexDerivativeTrace (pLeft.expr srcLeft) w.trace) = true :=
        hLeft.mp hsep.1
      have hRightFalse :
          nullable (regexDerivativeTrace (pRight.expr srcRight) w.trace) = false := by
        apply bool_eq_false_of_ne_true
        intro hTrue
        exact hsep.2 (hRight.mpr hTrue)
      exact Or.inl ⟨hLeftTrue, hRightFalse⟩
  | inr hsep =>
      have hRightTrue :
          nullable (regexDerivativeTrace (pRight.expr srcRight) w.trace) = true :=
        hRight.mp hsep.1
      have hLeftFalse :
          nullable (regexDerivativeTrace (pLeft.expr srcLeft) w.trace) = false := by
        apply bool_eq_false_of_ne_true
        intro hTrue
        exact hsep.2 (hLeft.mpr hTrue)
      exact Or.inr ⟨hRightTrue, hLeftFalse⟩

def regex_separator_to_recovered_distinguishing_trace
    {vis : Type}
    [DecidableEq vis]
    {mLeft mRight : ResidualTraceMachine vis}
    (pLeft : ResidualRegexPresentation mLeft)
    (pRight : ResidualRegexPresentation mRight)
    {srcLeft : mLeft.State}
    {srcRight : mRight.State}
    (w : ResidualRegexSeparatingWitness pLeft pRight srcLeft srcRight) :
    RecoveredDistinguishingTraceWitness mLeft mRight srcLeft srcRight := by
  have hLeft :=
    regexPresentation_accepts_iff_nullable_derivativeTrace pLeft srcLeft w.trace
  have hRight :=
    regexPresentation_accepts_iff_nullable_derivativeTrace pRight srcRight w.trace
  refine
    { trace := w.trace
      distinguishes := ?_ }
  cases w.separates with
  | inl hsep =>
      refine Or.inl ?_
      constructor
      · exact hLeft.mpr hsep.1
      · intro hacc
        have hTrue := hRight.mp hacc
        rw [hsep.2] at hTrue
        cases hTrue
  | inr hsep =>
      refine Or.inr ?_
      constructor
      · exact hRight.mpr hsep.1
      · intro hacc
        have hTrue := hLeft.mp hacc
        rw [hsep.2] at hTrue
        cases hTrue

theorem exists_recovered_distinguishing_trace_iff_exists_regex_separator
    {vis : Type}
    [DecidableEq vis]
    {mLeft mRight : ResidualTraceMachine vis}
    (pLeft : ResidualRegexPresentation mLeft)
    (pRight : ResidualRegexPresentation mRight)
    {srcLeft : mLeft.State}
    {srcRight : mRight.State} :
    Nonempty (RecoveredDistinguishingTraceWitness mLeft mRight srcLeft srcRight) <->
      Nonempty (ResidualRegexSeparatingWitness pLeft pRight srcLeft srcRight) := by
  constructor
  · intro hw
    rcases hw with ⟨w⟩
    exact ⟨recovered_distinguishing_trace_to_regex_separator pLeft pRight w⟩
  · intro hw
    rcases hw with ⟨w⟩
    exact ⟨regex_separator_to_recovered_distinguishing_trace pLeft pRight w⟩

theorem effective_recovered_change_iff_exists_regex_separator
    {vis : Type}
    [DecidableEq vis]
    {mLeft mRight : ResidualTraceMachine vis}
    (pLeft : ResidualRegexPresentation mLeft)
    (pRight : ResidualRegexPresentation mRight)
    {srcLeft : mLeft.State}
    {srcRight : mRight.State} :
    effectiveRecoveredChange mLeft mRight srcLeft srcRight <-> 
      Nonempty (ResidualRegexSeparatingWitness pLeft pRight srcLeft srcRight) := by
  calc
    effectiveRecoveredChange mLeft mRight srcLeft srcRight <->
      Nonempty (RecoveredDistinguishingTraceWitness mLeft mRight srcLeft srcRight) :=
        effective_recovered_change_iff_exists_distinguishing_trace
    _ <-> Nonempty (ResidualRegexSeparatingWitness pLeft pRight srcLeft srcRight) :=
        exists_recovered_distinguishing_trace_iff_exists_regex_separator pLeft pRight

def derivativeSeparationAtDepth
    {vis : Type}
    [DecidableEq vis]
    {mLeft mRight : ResidualTraceMachine vis}
    (pLeft : ResidualRegexPresentation mLeft)
    (pRight : ResidualRegexPresentation mRight)
    (srcLeft : mLeft.State)
    (srcRight : mRight.State)
    (depth : Nat) : Prop :=
  Exists fun trace : Trace vis =>
    trace.length = depth /\
      Not (
        nullable (regexDerivativeTrace (pLeft.expr srcLeft) trace) =
          nullable (regexDerivativeTrace (pRight.expr srcRight) trace))

structure MinimalRecoveredDistinguishingTraceWitness
    {vis : Type}
    {mLeft mRight : ResidualTraceMachine vis}
    (srcLeft : mLeft.State)
    (srcRight : mRight.State)
    extends RecoveredDistinguishingTraceWitness mLeft mRight srcLeft srcRight where
  shortest :
    forall trace' : Trace vis,
      trace'.length < trace.length ->
        (mLeft.language srcLeft trace' <-> mRight.language srcRight trace')

theorem minimal_recovered_distinguishing_trace_yields_minimal_derivative_depth
    {vis : Type}
    [DecidableEq vis]
    {mLeft mRight : ResidualTraceMachine vis}
    (pLeft : ResidualRegexPresentation mLeft)
    (pRight : ResidualRegexPresentation mRight)
    {srcLeft : mLeft.State}
    {srcRight : mRight.State}
    (w : MinimalRecoveredDistinguishingTraceWitness srcLeft srcRight) :
    derivativeSeparationAtDepth pLeft pRight srcLeft srcRight w.trace.length /\
      forall depth : Nat,
        depth < w.trace.length ->
          Not (derivativeSeparationAtDepth pLeft pRight srcLeft srcRight depth) := by
  constructor
  · refine ⟨w.trace, rfl, ?_⟩
    intro hEq
    have hAgree :=
      (regexPresentations_trace_agree_iff_nullable_derivative_eq pLeft pRight srcLeft srcRight w.trace).mpr hEq
    cases w.distinguishes with
    | inl hsep =>
        exact hsep.2 (hAgree.mp hsep.1)
    | inr hsep =>
        exact hsep.2 (hAgree.mpr hsep.1)
  · intro depth hlt
    intro hdepth
    rcases hdepth with ⟨trace, hlen, hneq⟩
    have hAgreeShort := w.shortest trace (by simpa [hlen] using hlt)
    exact hneq
      ((regexPresentations_trace_agree_iff_nullable_derivative_eq pLeft pRight srcLeft srcRight trace).mp hAgreeShort)

end ObfuscationMath.Theorems.ObservableResidualRegexSeparation
