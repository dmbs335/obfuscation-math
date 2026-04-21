import ObfuscationMath.Core.ObservableBisimulation
import ObfuscationMath.Core.ObservableTrace

namespace ObfuscationMath.Theorems.ObservableBisimulationTrace

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableBisimulation

def traceEquivalentUnder
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    (gLeft : ObservableGraph alpha vis)
    (gRight : ObservableGraph beta vis)
    (srcLeft : alpha)
    (srcRight : beta) : Prop :=
  forall trace,
    graphAcceptsTrace gLeft srcLeft trace <-> graphAcceptsTrace gRight srcRight trace

theorem bisimulation_preserves_trace_left_to_right
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    {gLeft : ObservableGraph alpha vis}
    {gRight : ObservableGraph beta vis}
    {r : alpha -> beta -> Prop}
    (b : ObservableBisimulation gLeft gRight r) :
    forall {srcLeft srcRight trace dstLeft},
      r srcLeft srcRight ->
      graphTrace gLeft srcLeft trace dstLeft ->
      Exists fun dstRight => graphTrace gRight srcRight trace dstRight /\ r dstLeft dstRight := by
  intro srcLeft srcRight trace
  induction trace generalizing srcLeft srcRight with
  | nil =>
      intro dstLeft hrel htrace
      simp [graphTrace] at htrace
      cases htrace
      exact ⟨srcRight, by simp [graphTrace], hrel⟩
  | cons act rest ih =>
      intro dstLeft hrel htrace
      simp [graphTrace] at htrace
      rcases htrace with ⟨midLeft, hedgeLeft, htraceLeft⟩
      rcases b.forth hrel hedgeLeft with ⟨midRight, hedgeRight, hrelMid⟩
      rcases ih hrelMid htraceLeft with ⟨dstRight, htraceRight, hrelDst⟩
      refine ⟨dstRight, ?_, hrelDst⟩
      exact ⟨midRight, hedgeRight, htraceRight⟩

theorem bisimulation_preserves_trace_right_to_left
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    {gLeft : ObservableGraph alpha vis}
    {gRight : ObservableGraph beta vis}
    {r : alpha -> beta -> Prop}
    (b : ObservableBisimulation gLeft gRight r) :
    forall {srcLeft srcRight trace dstRight},
      r srcLeft srcRight ->
      graphTrace gRight srcRight trace dstRight ->
      Exists fun dstLeft => graphTrace gLeft srcLeft trace dstLeft /\ r dstLeft dstRight := by
  intro srcLeft srcRight trace dstRight hrel htrace
  simpa [converseRelation] using
    (bisimulation_preserves_trace_left_to_right (b := converse_is_bisimulation b)
      (srcLeft := srcRight) (srcRight := srcLeft) (trace := trace) (dstLeft := dstRight) hrel htrace)

theorem bisimilar_nodes_have_same_trace_language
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
    traceEquivalentUnder gLeft gRight srcLeft srcRight := by
  intro trace
  constructor
  · intro htrace
    rcases htrace with ⟨dstLeft, hpathLeft⟩
    rcases bisimulation_preserves_trace_left_to_right b hrel hpathLeft with ⟨dstRight, hpathRight, _⟩
    exact ⟨dstRight, hpathRight⟩
  · intro htrace
    rcases htrace with ⟨dstRight, hpathRight⟩
    rcases bisimulation_preserves_trace_right_to_left b hrel hpathRight with ⟨dstLeft, hpathLeft, _⟩
    exact ⟨dstLeft, hpathLeft⟩

end ObfuscationMath.Theorems.ObservableBisimulationTrace
