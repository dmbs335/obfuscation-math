import ObfuscationMath.Core.CFG
import ObfuscationMath.Core.ObservationalCongruence

namespace ObfuscationMath.Theorems.ObservationalRecoverability

open ObfuscationMath.Core.CFG
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservationalCongruence

def observableGraphRecoverable {m : ObservationMachine} (c : ObservationalCongruence m)
    [DecidableEq c.Class] [DecidableEq m.Visible] : Prop :=
  forall src act dst,
    observableGraphHasEdge (recoveredObservableGraph c) src act dst <->
      semanticObservableEdge c src act dst

theorem finite_observational_congruence_implies_observable_recoverable
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible] :
    observableGraphRecoverable c := by
  intro src act dst
  exact recovered_observable_graph_exact c src act dst

def observableClassSuccessors {m : ObservationMachine} (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    (src : c.Class) : List c.Class :=
  (recoveredObservableSuccessors c src).map Prod.snd

def reachableObservableClasses {m : ObservationMachine} (c : ObservationalCongruence m)
    [DecidableEq c.Class] : List c.Class :=
  reachableClosure (observableClassSuccessors c) c.classes.length [initialClass c]

def reachableObservableGraph {m : ObservationMachine} (c : ObservationalCongruence m)
    [DecidableEq c.Class] : ObservableGraph c.Class m.Visible :=
  (reachableObservableClasses c).bind fun src =>
    (recoveredObservableSuccessors c src).map fun edge => (src, edge)

theorem observable_reachable_exploration_terminates
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class] :
    Exists fun nodes => reachableObservableClasses c = nodes := by
  exact reachableClosure_terminates (observableClassSuccessors c) c.classes.length
    [initialClass c]

theorem reachable_observable_graph_sound
    {m : ObservationMachine}
    (c : ObservationalCongruence m)
    [DecidableEq c.Class]
    [DecidableEq m.Visible]
    {src : c.Class}
    {act : m.Visible}
    {dst : c.Class} :
    observableGraphHasEdge (reachableObservableGraph c) src act dst ->
    semanticObservableEdge c src act dst := by
  intro h
  rw [observableGraphHasEdge] at h
  rcases List.mem_bind.mp h with ⟨src', _, hedge⟩
  rcases List.mem_map.mp hedge with ⟨edge, hedgeMem, hedgeEq⟩
  cases hedgeEq
  exact recovered_observable_successors_sound c hedgeMem

end ObfuscationMath.Theorems.ObservationalRecoverability
