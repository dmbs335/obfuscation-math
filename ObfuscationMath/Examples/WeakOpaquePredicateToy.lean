import ObfuscationMath.Theorems.WeakObservationRecoverability

namespace ObfuscationMath.Examples.WeakOpaquePredicateToy

open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.WeakObservation
open ObfuscationMath.Core.ObservationalCongruence
open ObfuscationMath.Theorems.WeakObservationRecoverability

inductive WeakToyVisible where
  | emit
deriving DecidableEq, Repr

inductive WeakToyAnchor where
  | body
  | done
deriving DecidableEq, Repr

inductive WeakToyState where
  | entry
  | body
  | exit
deriving DecidableEq, Repr

inductive WeakToyClass where
  | body
  | done
deriving DecidableEq, Repr

def weakToyStep : WeakToyState -> List (WeakEdge WeakToyVisible WeakToyState)
  | WeakToyState.entry => [(none, WeakToyState.body)]
  | WeakToyState.body => [(some WeakToyVisible.emit, WeakToyState.exit)]
  | WeakToyState.exit => []

def weakToyAnchor : WeakToyState -> WeakToyAnchor
  | WeakToyState.entry => WeakToyAnchor.body
  | WeakToyState.body => WeakToyAnchor.body
  | WeakToyState.exit => WeakToyAnchor.done

def weakToyClassOf : WeakToyState -> WeakToyClass
  | WeakToyState.entry => WeakToyClass.body
  | WeakToyState.body => WeakToyClass.body
  | WeakToyState.exit => WeakToyClass.done

def weakToyMachine : WeakStepMachine where
  ConcreteState := WeakToyState
  Visible := WeakToyVisible
  Anchor := WeakToyAnchor
  initial := WeakToyState.entry
  step := weakToyStep
  anchor := weakToyAnchor
  anchors := [WeakToyAnchor.body, WeakToyAnchor.done]
  anchor_mem := by
    intro s
    cases s with
    | entry =>
        exact List.mem_cons_self _ _
    | body =>
        exact List.mem_cons_self _ _
    | exit =>
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  states := [WeakToyState.entry, WeakToyState.body, WeakToyState.exit]
  state_mem := by
    intro s
    cases s with
    | entry =>
        exact List.mem_cons_self _ _
    | body =>
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    | exit =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

instance : DecidableEq weakToyMachine.ConcreteState := by
  change DecidableEq WeakToyState
  infer_instance

instance : DecidableEq weakToyMachine.Visible := by
  change DecidableEq WeakToyVisible
  infer_instance

def weakToyAnchorOfClass : WeakToyClass -> WeakToyAnchor
  | WeakToyClass.body => WeakToyAnchor.body
  | WeakToyClass.done => WeakToyAnchor.done

theorem weakToyAnchor_factors_through_class (s : WeakToyState) :
    weakToyAnchor s = weakToyAnchorOfClass (weakToyClassOf s) := by
  cases s <;> rfl

def weakToyObserveOfClass : WeakToyClass -> List (Prod WeakToyVisible WeakToyClass)
  | WeakToyClass.body => [(WeakToyVisible.emit, WeakToyClass.done)]
  | WeakToyClass.done => []

theorem weakToyObserve_factors_through_class (s : WeakToyState) :
    ((weakObserve (m := weakToyMachine) s).map fun observation =>
      (observation.1, weakToyClassOf observation.2)) =
      weakToyObserveOfClass (weakToyClassOf s) := by
  cases s <;> rfl

def weakToyObservationMachine : ObservationMachine :=
  toObservationMachine (m := weakToyMachine)

instance : DecidableEq weakToyObservationMachine.Visible := by
  change DecidableEq WeakToyVisible
  infer_instance

instance : DecidableEq (toObservationMachine (m := weakToyMachine)).Visible := by
  change DecidableEq WeakToyVisible
  infer_instance

def weakToyCongruence : WeakObservationalCongruence weakToyMachine where
  Class := WeakToyClass
  classOf := weakToyClassOf
  classes := [WeakToyClass.body, WeakToyClass.done]
  class_mem := by
    intro s
    cases s with
    | entry =>
        exact List.mem_cons_self _ _
    | body =>
        exact List.mem_cons_self _ _
    | exit =>
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  representatives := [WeakToyState.entry, WeakToyState.exit]
  covers_class := by
    intro q _
    cases q with
    | body =>
        exact ⟨WeakToyState.entry, List.mem_cons_self _ _, rfl⟩
    | done =>
        exact ⟨WeakToyState.exit, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩
  same_class_same_anchor := by
    intro s1 s2 hclass
    change weakToyAnchor s1 = weakToyAnchor s2
    rw [weakToyAnchor_factors_through_class s1, weakToyAnchor_factors_through_class s2, hclass]
  observe_class_faithful := by
    intro s1 s2 hclass edge
    change
      List.Mem edge
        (((weakObserve (m := weakToyMachine) s1).map fun observation =>
          (observation.1, weakToyClassOf observation.2))) <->
      List.Mem edge
        (((weakObserve (m := weakToyMachine) s2).map fun observation =>
          (observation.1, weakToyClassOf observation.2)))
    rw [weakToyObserve_factors_through_class s1, weakToyObserve_factors_through_class s2, hclass]

instance : DecidableEq weakToyCongruence.Class := by
  change DecidableEq WeakToyClass
  infer_instance

theorem weakToyProjectedObserve_eq (s : WeakToyState) :
    projectedObserve weakToyCongruence s = weakToyObserveOfClass (weakToyClassOf s) := by
  change
    ((weakObserve (m := weakToyMachine) s).map fun observation =>
      (observation.1, weakToyClassOf observation.2)) =
      weakToyObserveOfClass (weakToyClassOf s)
  exact weakToyObserve_factors_through_class s

example :
    weakObservableGraphRecoverable weakToyCongruence := by
  exact finite_tau_labeled_congruence_implies_observable_recoverable weakToyCongruence

example :
    observableGraphHasEdge (recoveredObservableGraph weakToyCongruence)
      WeakToyClass.body WeakToyVisible.emit WeakToyClass.done := by
  have hsemantic :
      semanticObservableEdge weakToyCongruence
        WeakToyClass.body WeakToyVisible.emit WeakToyClass.done := by
    refine ⟨WeakToyState.entry, rfl, ?_⟩
    rw [weakToyProjectedObserve_eq WeakToyState.entry]
    exact List.mem_cons_self _ _
  exact
    (finite_tau_labeled_congruence_implies_observable_recoverable weakToyCongruence
      WeakToyClass.body WeakToyVisible.emit WeakToyClass.done).2 hsemantic

end ObfuscationMath.Examples.WeakOpaquePredicateToy
