import ObfuscationMath.Theorems.ObservableBisimulationTrace

namespace ObfuscationMath.Examples.BisimulationMinimizationToy

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableBisimulation
open ObfuscationMath.Theorems.ObservableBisimulationTrace

inductive ToyVisible where
  | emit
deriving DecidableEq, Repr

inductive ToyState where
  | body
  | done
deriving DecidableEq, Repr

def toyGraph : ObservableGraph ToyState ToyVisible :=
  [ (ToyState.body, (ToyVisible.emit, ToyState.done)) ]

theorem toy_graph_self_bisimulation :
    ObservableBisimulation toyGraph toyGraph Eq := by
  refine ObservableBisimulation.mk ?_ ?_
  · intro srcLeft srcRight act dstLeft hrel hedge
    cases hrel
    exact Exists.intro dstLeft (by
      constructor
      · exact hedge
      · rfl)
  · intro srcLeft srcRight act dstRight hrel hedge
    cases hrel
    exact Exists.intro dstRight (by
      constructor
      · exact hedge
      · rfl)

example :
    traceEquivalentUnder toyGraph toyGraph ToyState.body ToyState.body := by
  exact bisimilar_nodes_have_same_trace_language toy_graph_self_bisimulation rfl

example :
    graphAcceptsTrace toyGraph ToyState.body [ToyVisible.emit] <->
      graphAcceptsTrace toyGraph ToyState.body [ToyVisible.emit] := by
  exact bisimilar_nodes_have_same_trace_language toy_graph_self_bisimulation rfl [ToyVisible.emit]

end ObfuscationMath.Examples.BisimulationMinimizationToy
