import ObfuscationMath.Theorems.ObservableQuotientMinimization
import ObfuscationMath.Theorems.ObservableBisimulationTrace

namespace ObfuscationMath.Examples.QuotientMinimizationToy

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Theorems.ObservableBisimulationTrace
open ObfuscationMath.Theorems.ObservableQuotientMinimization

inductive ToyVisible where
  | emit
deriving DecidableEq, Repr

inductive WideState where
  | left
  | right
  | done
deriving DecidableEq, Repr

inductive WideClass where
  | body
  | done
deriving DecidableEq, Repr

def wideGraph : ObservableGraph WideState ToyVisible :=
  [ (WideState.left, (ToyVisible.emit, WideState.done))
  , (WideState.right, (ToyVisible.emit, WideState.done))
  ]

def wideClassOf : WideState -> WideClass
  | WideState.left => WideClass.body
  | WideState.right => WideClass.body
  | WideState.done => WideClass.done

def wideProjectedOfClass : WideClass -> List (Prod ToyVisible WideClass)
  | WideClass.body => [(ToyVisible.emit, WideClass.done)]
  | WideClass.done => []

theorem wide_projected_successors_factor (s : WideState) :
    ((graphSuccessors wideGraph s).map fun observation =>
      (observation.1, wideClassOf observation.2)) =
      wideProjectedOfClass (wideClassOf s) := by
  cases s <;> rfl

def wideQuotient : ObservableGraphQuotient wideGraph where
  Class := WideClass
  classOf := wideClassOf
  classes := [WideClass.body, WideClass.done]
  class_mem := by
    intro s
    cases s with
    | left =>
        exact List.mem_cons_self _ _
    | right =>
        exact List.mem_cons_self _ _
    | done =>
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  representatives := [WideState.left, WideState.done]
  covers_class := by
    intro cls _
    cases cls with
    | body =>
        exact ⟨WideState.left, List.mem_cons_self _ _, rfl⟩
    | done =>
        exact ⟨WideState.done, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩
  edge_class_faithful := by
    intro s1 s2 hclass edge
    rw [wide_projected_successors_factor s1, wide_projected_successors_factor s2, hclass]

instance : DecidableEq wideQuotient.Class := by
  change DecidableEq WideClass
  infer_instance

example :
    traceEquivalentUnder wideGraph (quotientGraph wideQuotient)
      WideState.left WideClass.body := by
  exact quotient_map_preserves_trace_language wideQuotient WideState.left

example :
    graphAcceptsTrace wideGraph WideState.left [ToyVisible.emit] <->
      graphAcceptsTrace (quotientGraph wideQuotient) WideClass.body [ToyVisible.emit] := by
  exact quotient_map_preserves_trace_membership wideQuotient WideState.left [ToyVisible.emit]

end ObfuscationMath.Examples.QuotientMinimizationToy
