import ObfuscationMath.Theorems.ObservationalRecoverability

namespace ObfuscationMath.Examples.OpaquePredicateToy

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservationalCongruence
open ObfuscationMath.Theorems.ObservationalRecoverability

inductive ToyVisible where
  | emit
deriving DecidableEq, Repr

inductive ToyAnchor where
  | body
  | done
deriving DecidableEq, Repr

inductive ToyState where
  | entry
  | junkLeft
  | junkRight
  | exit
deriving DecidableEq, Repr

inductive ToyClass where
  | body
  | done
deriving DecidableEq, Repr

def toyObserve : ToyState -> List (Prod ToyVisible ToyState)
  | ToyState.entry => [(ToyVisible.emit, ToyState.exit)]
  | ToyState.junkLeft => [(ToyVisible.emit, ToyState.exit)]
  | ToyState.junkRight => [(ToyVisible.emit, ToyState.exit)]
  | ToyState.exit => []

def toyAnchor : ToyState -> ToyAnchor
  | ToyState.entry => ToyAnchor.body
  | ToyState.junkLeft => ToyAnchor.body
  | ToyState.junkRight => ToyAnchor.body
  | ToyState.exit => ToyAnchor.done

def toyClassOf : ToyState -> ToyClass
  | ToyState.entry => ToyClass.body
  | ToyState.junkLeft => ToyClass.body
  | ToyState.junkRight => ToyClass.body
  | ToyState.exit => ToyClass.done

def toyAnchorOfClass : ToyClass -> ToyAnchor
  | ToyClass.body => ToyAnchor.body
  | ToyClass.done => ToyAnchor.done

theorem toyAnchor_factors_through_class (s : ToyState) :
    toyAnchor s = toyAnchorOfClass (toyClassOf s) := by
  cases s <;> rfl

def toyProjectedObserveRaw (s : ToyState) : List (Prod ToyVisible ToyClass) :=
  (toyObserve s).map fun observation => (observation.1, toyClassOf observation.2)

def toyProjectedObserveOfClass : ToyClass -> List (Prod ToyVisible ToyClass)
  | ToyClass.body => [(ToyVisible.emit, ToyClass.done)]
  | ToyClass.done => []

theorem toyProjectedObserve_factors_through_class (s : ToyState) :
    toyProjectedObserveRaw s = toyProjectedObserveOfClass (toyClassOf s) := by
  cases s <;> rfl

def toyMachine : ObservationMachine where
  ConcreteState := ToyState
  Visible := ToyVisible
  Anchor := ToyAnchor
  initial := ToyState.entry
  observe := toyObserve
  anchor := toyAnchor
  anchors := [ToyAnchor.body, ToyAnchor.done]
  anchor_mem := by
    intro s
    cases s with
    | entry =>
        exact List.mem_cons_self _ _
    | junkLeft =>
        exact List.mem_cons_self _ _
    | junkRight =>
        exact List.mem_cons_self _ _
    | exit =>
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

def toyCongruence : ObservationalCongruence toyMachine where
  Class := ToyClass
  classOf := toyClassOf
  classes := [ToyClass.body, ToyClass.done]
  class_mem := by
    intro s
    cases s with
    | entry =>
        exact List.mem_cons_self _ _
    | junkLeft =>
        exact List.mem_cons_self _ _
    | junkRight =>
        exact List.mem_cons_self _ _
    | exit =>
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  representatives := [ToyState.entry, ToyState.exit]
  covers_class := by
    intro q _
    cases q with
    | body =>
        exact ⟨ToyState.entry, List.mem_cons_self _ _, rfl⟩
    | done =>
        exact ⟨ToyState.exit, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩
  same_class_same_anchor := by
    intro s1 s2 hclass
    change toyAnchor s1 = toyAnchor s2
    rw [toyAnchor_factors_through_class s1, toyAnchor_factors_through_class s2, hclass]
  observe_class_faithful := by
    intro s1 s2 hclass edge
    have hs1 :
        ((toyMachine.observe s1).map fun observation => (observation.1, toyClassOf observation.2)) =
          toyProjectedObserveOfClass (toyClassOf s1) := by
      cases s1 <;> rfl
    have hs2 :
        ((toyMachine.observe s2).map fun observation => (observation.1, toyClassOf observation.2)) =
          toyProjectedObserveOfClass (toyClassOf s2) := by
      cases s2 <;> rfl
    rw [hs1, hs2, hclass]

instance : DecidableEq toyMachine.Visible := by
  change DecidableEq ToyVisible
  infer_instance

instance : DecidableEq toyCongruence.Class := by
  change DecidableEq ToyClass
  infer_instance

theorem toyProjectedObserve_eq (s : ToyState) :
    projectedObserve toyCongruence s = toyProjectedObserveOfClass (toyClassOf s) := by
  cases s <;> rfl

example :
    observableGraphRecoverable toyCongruence := by
  exact finite_observational_congruence_implies_observable_recoverable toyCongruence

example :
    observableGraphHasEdge (recoveredObservableGraph toyCongruence)
      ToyClass.body ToyVisible.emit ToyClass.done := by
  have hsemantic :
      semanticObservableEdge toyCongruence ToyClass.body ToyVisible.emit ToyClass.done := by
    refine ⟨ToyState.entry, rfl, ?_⟩
    rw [toyProjectedObserve_eq ToyState.entry]
    exact List.mem_cons_self _ _
  exact
    (finite_observational_congruence_implies_observable_recoverable toyCongruence
      ToyClass.body ToyVisible.emit ToyClass.done).2 hsemantic

end ObfuscationMath.Examples.OpaquePredicateToy
