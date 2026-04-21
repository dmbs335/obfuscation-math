import ObfuscationMath.Theorems.ObservableBisimulationTrace
import ObfuscationMath.Theorems.ObservableResidualMachine

namespace ObfuscationMath.Theorems.ObfuscationAwareDiff

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableBisimulation
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableBisimulationTrace
open ObfuscationMath.Theorems.ObservableResidualMachine
open ObfuscationMath.Theorems.ObservableResidualTraceQuotient

attribute [local instance] Classical.propDecidable

abbrev noEffectiveGraphChange
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    (gLeft : ObservableGraph alpha vis)
    (gRight : ObservableGraph beta vis)
    (srcLeft : alpha)
    (srcRight : beta) : Prop :=
  traceEquivalentUnder gLeft gRight srcLeft srcRight

def effectiveGraphChange
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    (gLeft : ObservableGraph alpha vis)
    (gRight : ObservableGraph beta vis)
    (srcLeft : alpha)
    (srcRight : beta) : Prop :=
  Not (noEffectiveGraphChange gLeft gRight srcLeft srcRight)

structure GraphDistinguishingTraceWitness
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    (gLeft : ObservableGraph alpha vis)
    (gRight : ObservableGraph beta vis)
    (srcLeft : alpha)
    (srcRight : beta) where
  trace : Trace vis
  distinguishes :
    (graphAcceptsTrace gLeft srcLeft trace /\ Not (graphAcceptsTrace gRight srcRight trace)) \/
    (graphAcceptsTrace gRight srcRight trace /\ Not (graphAcceptsTrace gLeft srcLeft trace))

theorem no_effective_graph_change_of_bisimulation
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    {gLeft : ObservableGraph alpha vis}
    {gRight : ObservableGraph beta vis}
    {r : alpha -> beta -> Prop}
    (b : ObservableBisimulation gLeft gRight r)
    {srcLeft : alpha}
    {srcRight : beta}
    (hrel : r srcLeft srcRight) :
    noEffectiveGraphChange gLeft gRight srcLeft srcRight :=
  bisimilar_nodes_have_same_trace_language b hrel

theorem effective_graph_change_iff_exists_distinguishing_trace
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    {gLeft : ObservableGraph alpha vis}
    {gRight : ObservableGraph beta vis}
    {srcLeft : alpha}
    {srcRight : beta} :
    effectiveGraphChange gLeft gRight srcLeft srcRight <->
      Nonempty (GraphDistinguishingTraceWitness gLeft gRight srcLeft srcRight) := by
  exact Iff.intro
    (fun hchange =>
      by
        unfold effectiveGraphChange noEffectiveGraphChange traceEquivalentUnder at hchange
        have hdistinguishes :
            Exists fun trace : Trace vis =>
              Not
                (graphAcceptsTrace gLeft srcLeft trace <->
                  graphAcceptsTrace gRight srcRight trace) :=
          (Classical.not_forall).mp hchange
        cases hdistinguishes with
        | intro trace htrace =>
        by_cases hLeft : graphAcceptsTrace gLeft srcLeft trace
        · by_cases hRight : graphAcceptsTrace gRight srcRight trace
          · exact False.elim (htrace (Iff.intro (fun _ => hRight) (fun _ => hLeft)))
          · exact Nonempty.intro
              { trace := trace
                distinguishes := Or.inl (And.intro hLeft hRight) }
        · by_cases hRight : graphAcceptsTrace gRight srcRight trace
          · exact Nonempty.intro
              { trace := trace
                distinguishes := Or.inr (And.intro hRight hLeft) }
          · exact False.elim
              (htrace
                (Iff.intro
                  (fun h => False.elim (hLeft h))
                  (fun h => False.elim (hRight h)))))
    (fun hwitness =>
      by
        unfold effectiveGraphChange noEffectiveGraphChange traceEquivalentUnder
        intro hsame
        cases hwitness with
        | intro witness =>
            cases witness with
            | mk trace hdistinguishes =>
                have htrace := hsame trace
                cases hdistinguishes with
                | inl hleft =>
                    exact hleft.2 (htrace.1 hleft.1)
                | inr hright =>
                    exact hright.2 (htrace.2 hright.1))

def noEffectiveRecoveredChange
    {vis : Type}
    (mLeft mRight : ResidualTraceMachine vis)
    (srcLeft : mLeft.State)
    (srcRight : mRight.State) : Prop :=
  forall trace, mLeft.language srcLeft trace <-> mRight.language srcRight trace

def effectiveRecoveredChange
    {vis : Type}
    (mLeft mRight : ResidualTraceMachine vis)
    (srcLeft : mLeft.State)
    (srcRight : mRight.State) : Prop :=
  Not (noEffectiveRecoveredChange mLeft mRight srcLeft srcRight)

structure RecoveredDistinguishingTraceWitness
    {vis : Type}
    (mLeft mRight : ResidualTraceMachine vis)
    (srcLeft : mLeft.State)
    (srcRight : mRight.State) where
  trace : Trace vis
  distinguishes :
    (mLeft.language srcLeft trace /\ Not (mRight.language srcRight trace)) \/
    (mRight.language srcRight trace /\ Not (mLeft.language srcLeft trace))

theorem no_effective_recovered_change_of_residual_machine_isomorphism
    {vis : Type}
    {mLeft mRight : ResidualTraceMachine vis}
    (iso : ResidualTraceMachineIsomorphism mLeft mRight)
    (srcLeft : mLeft.State) :
    noEffectiveRecoveredChange mLeft mRight srcLeft (iso.toFun srcLeft) := by
  intro trace
  exact Iff.of_eq (congrFun (iso.language_eq srcLeft) trace)

theorem effective_recovered_change_iff_exists_distinguishing_trace
    {vis : Type}
    {mLeft mRight : ResidualTraceMachine vis}
    {srcLeft : mLeft.State}
    {srcRight : mRight.State} :
    effectiveRecoveredChange mLeft mRight srcLeft srcRight <->
      Nonempty (RecoveredDistinguishingTraceWitness mLeft mRight srcLeft srcRight) := by
  exact Iff.intro
    (fun hchange =>
      by
        unfold effectiveRecoveredChange noEffectiveRecoveredChange at hchange
        have hdistinguishes :
            Exists fun trace : Trace vis =>
              Not (mLeft.language srcLeft trace <-> mRight.language srcRight trace) :=
          (Classical.not_forall).mp hchange
        cases hdistinguishes with
        | intro trace htrace =>
        by_cases hLeft : mLeft.language srcLeft trace
        · by_cases hRight : mRight.language srcRight trace
          · exact False.elim (htrace (Iff.intro (fun _ => hRight) (fun _ => hLeft)))
          · exact Nonempty.intro
              { trace := trace
                distinguishes := Or.inl (And.intro hLeft hRight) }
        · by_cases hRight : mRight.language srcRight trace
          · exact Nonempty.intro
              { trace := trace
                distinguishes := Or.inr (And.intro hRight hLeft) }
          · exact False.elim
              (htrace
                (Iff.intro
                  (fun h => False.elim (hLeft h))
                  (fun h => False.elim (hRight h)))))
    (fun hwitness =>
      by
        unfold effectiveRecoveredChange noEffectiveRecoveredChange
        intro hsame
        cases hwitness with
        | intro witness =>
            cases witness with
            | mk trace hdistinguishes =>
                have htrace := hsame trace
                cases hdistinguishes with
                | inl hleft =>
                    exact hleft.2 (htrace.1 hleft.1)
                | inr hright =>
                    exact hright.2 (htrace.2 hright.1))

theorem no_effective_recovered_change_of_canonical_isomorphism
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    {fgLeft : FiniteObservableGraph alpha vis}
    {fgRight : FiniteObservableGraph beta vis}
    (wLeft : ResidualTraceQuotientUniversalWitness fgLeft)
    (wRight : ResidualTraceQuotientUniversalWitness fgRight)
    [DecidableEq wLeft.partition.Class]
    [DecidableEq wRight.partition.Class]
    (iso : ResidualTraceMachineIsomorphism
      (canonicalResidualTraceMachine wLeft)
      (canonicalResidualTraceMachine wRight))
    (srcLeft : (canonicalResidualTraceMachine wLeft).State) :
    noEffectiveRecoveredChange
      (canonicalResidualTraceMachine wLeft)
      (canonicalResidualTraceMachine wRight)
      srcLeft
      (iso.toFun srcLeft) := by
  exact no_effective_recovered_change_of_residual_machine_isomorphism iso srcLeft

end ObfuscationMath.Theorems.ObfuscationAwareDiff
