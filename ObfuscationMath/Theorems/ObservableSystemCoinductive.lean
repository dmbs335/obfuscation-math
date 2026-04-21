import ObfuscationMath.Core.ObservableSystemBisimulation
import ObfuscationMath.Core.ObservableBisimulation

namespace ObfuscationMath.Theorems.ObservableSystemCoinductive

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.CoinductiveTrace
open ObfuscationMath.Core.ObservableSystem
open ObfuscationMath.Core.ObservableSystemBisimulation
open ObfuscationMath.Core.ObservableBisimulation

theorem bisimulation_preserves_system_trace_left_to_right
    {alpha beta vis : Type}
    {sysLeft : ObservableSystem alpha vis}
    {sysRight : ObservableSystem beta vis}
    {r : alpha -> beta -> Prop}
    (b : ObservableSystemBisimulation sysLeft sysRight r) :
    forall {srcLeft srcRight trace dstLeft},
      r srcLeft srcRight ->
      systemTrace sysLeft srcLeft trace dstLeft ->
      Exists fun dstRight =>
        systemTrace sysRight srcRight trace dstRight /\ r dstLeft dstRight := by
  intro srcLeft srcRight trace
  induction trace generalizing srcLeft srcRight with
  | nil =>
      intro dstLeft hrel htrace
      subst htrace
      exact Exists.intro srcRight (And.intro rfl hrel)
  | cons act rest ih =>
      intro dstLeft hrel htrace
      rcases htrace with ⟨midLeft, hedgeLeft, htraceLeft⟩
      rcases b.forth hrel hedgeLeft with ⟨midRight, hedgeRight, hrelMid⟩
      rcases ih hrelMid htraceLeft with ⟨dstRight, htraceRight, hrelDst⟩
      exact Exists.intro dstRight
        (And.intro
          (Exists.intro midRight (And.intro hedgeRight htraceRight))
          hrelDst)

theorem bisimulation_preserves_system_trace_right_to_left
    {alpha beta vis : Type}
    {sysLeft : ObservableSystem alpha vis}
    {sysRight : ObservableSystem beta vis}
    {r : alpha -> beta -> Prop}
    (b : ObservableSystemBisimulation sysLeft sysRight r) :
    forall {srcLeft srcRight trace dstRight},
      r srcLeft srcRight ->
      systemTrace sysRight srcRight trace dstRight ->
      Exists fun dstLeft =>
        systemTrace sysLeft srcLeft trace dstLeft /\ r dstLeft dstRight := by
  intro srcLeft srcRight trace
  induction trace generalizing srcLeft srcRight with
  | nil =>
      intro dstRight hrel htrace
      subst htrace
      exact Exists.intro srcLeft (And.intro rfl hrel)
  | cons act rest ih =>
      intro dstRight hrel htrace
      rcases htrace with ⟨midRight, hedgeRight, htraceRight⟩
      rcases b.back hrel hedgeRight with ⟨midLeft, hedgeLeft, hrelMid⟩
      rcases ih hrelMid htraceRight with ⟨dstLeft, htraceLeft, hrelDst⟩
      exact Exists.intro dstLeft
        (And.intro
          (Exists.intro midLeft (And.intro hedgeLeft htraceLeft))
          hrelDst)

theorem bisimilar_states_have_same_finite_trace_language_system
    {alpha beta vis : Type}
    {sysLeft : ObservableSystem alpha vis}
    {sysRight : ObservableSystem beta vis}
    {r : alpha -> beta -> Prop}
    (b : ObservableSystemBisimulation sysLeft sysRight r)
    {srcLeft : alpha}
    {srcRight : beta}
    (hrel : r srcLeft srcRight) :
    traceEquivalentUnderSystem sysLeft sysRight srcLeft srcRight := by
  intro trace
  constructor
  · intro htrace
    rcases htrace with ⟨dstLeft, hpathLeft⟩
    rcases bisimulation_preserves_system_trace_left_to_right b hrel hpathLeft with
      ⟨dstRight, hpathRight, _⟩
    exact Exists.intro dstRight hpathRight
  · intro htrace
    rcases htrace with ⟨dstRight, hpathRight⟩
    rcases bisimulation_preserves_system_trace_right_to_left b hrel hpathRight with
      ⟨dstLeft, hpathLeft, _⟩
    exact Exists.intro dstLeft hpathLeft

theorem finite_trace_equivalence_implies_cotrace_equivalence
    {alpha beta vis : Type}
    {sysLeft : ObservableSystem alpha vis}
    {sysRight : ObservableSystem beta vis}
    {srcLeft : alpha}
    {srcRight : beta}
    (htrace :
      traceEquivalentUnderSystem sysLeft sysRight srcLeft srcRight) :
    coTraceEquivalentUnderSystem sysLeft sysRight srcLeft srcRight := by
  intro trace
  constructor
  · intro hprefix n
    exact (htrace (cotracePrefix n trace)).1 (hprefix n)
  · intro hprefix n
    exact (htrace (cotracePrefix n trace)).2 (hprefix n)

theorem bisimilar_states_have_same_cotrace_prefix_language
    {alpha beta vis : Type}
    {sysLeft : ObservableSystem alpha vis}
    {sysRight : ObservableSystem beta vis}
    {r : alpha -> beta -> Prop}
    (b : ObservableSystemBisimulation sysLeft sysRight r)
    {srcLeft : alpha}
    {srcRight : beta}
    (hrel : r srcLeft srcRight) :
    coTraceEquivalentUnderSystem sysLeft sysRight srcLeft srcRight := by
  exact finite_trace_equivalence_implies_cotrace_equivalence
    (bisimilar_states_have_same_finite_trace_language_system b hrel)

def graphAsObservableSystem
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    (g : ObservableGraph alpha vis) :
    ObservableSystem alpha vis where
  step := observableGraphHasEdge g

def graphBisimulationAsSystem
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    {gLeft : ObservableGraph alpha vis}
    {gRight : ObservableGraph beta vis}
    {r : alpha -> beta -> Prop}
    (b : ObservableBisimulation gLeft gRight r) :
    ObservableSystemBisimulation
      (graphAsObservableSystem gLeft)
      (graphAsObservableSystem gRight)
      r where
  forth := by
    intro srcLeft srcRight act dstLeft hrel hedge
    exact b.forth hrel hedge
  back := by
    intro srcLeft srcRight act dstRight hrel hedge
    exact b.back hrel hedge

theorem graph_bisimilar_nodes_have_same_cotrace_prefix_language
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
    coTraceEquivalentUnderSystem
      (graphAsObservableSystem gLeft)
      (graphAsObservableSystem gRight)
      srcLeft
      srcRight := by
  exact bisimilar_states_have_same_cotrace_prefix_language
    (graphBisimulationAsSystem b)
    hrel

end ObfuscationMath.Theorems.ObservableSystemCoinductive
