import ObfuscationMath.Theorems.WeakObservationRecoverability
import ObfuscationMath.Theorems.WeakObservableTraceRecoverability

namespace ObfuscationMath.Applied.VM.WeakDispatcherQuotient

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.WeakObservation
open ObfuscationMath.Core.ObservationalCongruence
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Theorems.WeakObservationRecoverability
open ObfuscationMath.Theorems.WeakObservableTraceRecoverability
open ObfuscationMath.Theorems.ObservableTraceRecoverability

inductive WeakVMVisible where
  | pushLit
  | jumpZero
  | add
deriving DecidableEq, Repr

inductive WeakVMState where
  | entryZeroClean
  | entryZeroDirty
  | entryNonzeroClean
  | entryNonzeroDirty
  | pushZeroHandler
  | pushNonzeroHandler
  | jumpZeroHandler
  | addHandler
  | halt
deriving DecidableEq, Repr

inductive WeakVMClass where
  | pushZero
  | pushNonzero
  | zeroResult
  | nonzeroResult
  | halt
deriving DecidableEq, Repr

def weakDispatcherStep : WeakVMState -> List (WeakEdge WeakVMVisible WeakVMState)
  | WeakVMState.entryZeroClean => [(none, WeakVMState.pushZeroHandler)]
  | WeakVMState.entryZeroDirty => [(none, WeakVMState.pushZeroHandler)]
  | WeakVMState.entryNonzeroClean => [(none, WeakVMState.pushNonzeroHandler)]
  | WeakVMState.entryNonzeroDirty => [(none, WeakVMState.pushNonzeroHandler)]
  | WeakVMState.pushZeroHandler => [(some WeakVMVisible.pushLit, WeakVMState.jumpZeroHandler)]
  | WeakVMState.pushNonzeroHandler => [(some WeakVMVisible.pushLit, WeakVMState.addHandler)]
  | WeakVMState.jumpZeroHandler => [(some WeakVMVisible.jumpZero, WeakVMState.halt)]
  | WeakVMState.addHandler => [(some WeakVMVisible.add, WeakVMState.halt)]
  | WeakVMState.halt => []

def weakDispatcherClassOf : WeakVMState -> WeakVMClass
  | WeakVMState.entryZeroClean => WeakVMClass.pushZero
  | WeakVMState.entryZeroDirty => WeakVMClass.pushZero
  | WeakVMState.pushZeroHandler => WeakVMClass.pushZero
  | WeakVMState.entryNonzeroClean => WeakVMClass.pushNonzero
  | WeakVMState.entryNonzeroDirty => WeakVMClass.pushNonzero
  | WeakVMState.pushNonzeroHandler => WeakVMClass.pushNonzero
  | WeakVMState.jumpZeroHandler => WeakVMClass.zeroResult
  | WeakVMState.addHandler => WeakVMClass.nonzeroResult
  | WeakVMState.halt => WeakVMClass.halt

def weakDispatcherMachine : WeakStepMachine where
  ConcreteState := WeakVMState
  Visible := WeakVMVisible
  Anchor := WeakVMClass
  initial := WeakVMState.entryZeroClean
  step := weakDispatcherStep
  anchor := weakDispatcherClassOf
  anchors := [WeakVMClass.pushZero, WeakVMClass.pushNonzero, WeakVMClass.zeroResult,
    WeakVMClass.nonzeroResult, WeakVMClass.halt]
  anchor_mem := by
    intro s
    cases s with
    | entryZeroClean =>
        exact List.mem_cons_self _ _
    | entryZeroDirty =>
        exact List.mem_cons_self _ _
    | pushZeroHandler =>
        exact List.mem_cons_self _ _
    | entryNonzeroClean =>
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    | entryNonzeroDirty =>
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    | pushNonzeroHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    | jumpZeroHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    | addHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    | halt =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
  states :=
    [ WeakVMState.entryZeroClean
    , WeakVMState.entryZeroDirty
    , WeakVMState.entryNonzeroClean
    , WeakVMState.entryNonzeroDirty
    , WeakVMState.pushZeroHandler
    , WeakVMState.pushNonzeroHandler
    , WeakVMState.jumpZeroHandler
    , WeakVMState.addHandler
    , WeakVMState.halt
    ]
  state_mem := by
    intro s
    cases s with
    | entryZeroClean =>
        exact List.mem_cons_self _ _
    | entryZeroDirty =>
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    | entryNonzeroClean =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    | entryNonzeroDirty =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    | pushZeroHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
    | pushNonzeroHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
    | jumpZeroHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))
    | addHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))))
    | halt =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))))

instance : DecidableEq weakDispatcherMachine.ConcreteState := by
  change DecidableEq WeakVMState
  infer_instance

instance : DecidableEq weakDispatcherMachine.Visible := by
  change DecidableEq WeakVMVisible
  infer_instance

instance : DecidableEq (toObservationMachine (m := weakDispatcherMachine)).Visible := by
  change DecidableEq WeakVMVisible
  infer_instance

theorem weakDispatcherObservationMachine_observe_eq (s : WeakVMState) :
    (toObservationMachine (m := weakDispatcherMachine)).observe s =
      weakObserve (m := weakDispatcherMachine) s := by
  cases s <;> rfl

theorem weakObserve_entryZeroClean :
    weakObserve (m := weakDispatcherMachine) WeakVMState.entryZeroClean =
      [(WeakVMVisible.pushLit, WeakVMState.jumpZeroHandler)] := by
  rfl

theorem weakObserve_entryZeroDirty :
    weakObserve (m := weakDispatcherMachine) WeakVMState.entryZeroDirty =
      [(WeakVMVisible.pushLit, WeakVMState.jumpZeroHandler)] := by
  rfl

theorem weakObserve_pushZeroHandler :
    weakObserve (m := weakDispatcherMachine) WeakVMState.pushZeroHandler =
      [(WeakVMVisible.pushLit, WeakVMState.jumpZeroHandler)] := by
  rfl

theorem weakObserve_entryNonzeroClean :
    weakObserve (m := weakDispatcherMachine) WeakVMState.entryNonzeroClean =
      [(WeakVMVisible.pushLit, WeakVMState.addHandler)] := by
  rfl

theorem weakObserve_entryNonzeroDirty :
    weakObserve (m := weakDispatcherMachine) WeakVMState.entryNonzeroDirty =
      [(WeakVMVisible.pushLit, WeakVMState.addHandler)] := by
  rfl

theorem weakObserve_pushNonzeroHandler :
    weakObserve (m := weakDispatcherMachine) WeakVMState.pushNonzeroHandler =
      [(WeakVMVisible.pushLit, WeakVMState.addHandler)] := by
  rfl

theorem weakObserve_jumpZeroHandler :
    weakObserve (m := weakDispatcherMachine) WeakVMState.jumpZeroHandler =
      [(WeakVMVisible.jumpZero, WeakVMState.halt)] := by
  rfl

theorem weakObserve_addHandler :
    weakObserve (m := weakDispatcherMachine) WeakVMState.addHandler =
      [(WeakVMVisible.add, WeakVMState.halt)] := by
  rfl

theorem weakObserve_halt :
    weakObserve (m := weakDispatcherMachine) WeakVMState.halt = [] := by
  rfl

def weakDispatcherProjectedObserveOfClass :
    WeakVMClass -> List (Prod WeakVMVisible WeakVMClass)
  | WeakVMClass.pushZero => [(WeakVMVisible.pushLit, WeakVMClass.zeroResult)]
  | WeakVMClass.pushNonzero => [(WeakVMVisible.pushLit, WeakVMClass.nonzeroResult)]
  | WeakVMClass.zeroResult => [(WeakVMVisible.jumpZero, WeakVMClass.halt)]
  | WeakVMClass.nonzeroResult => [(WeakVMVisible.add, WeakVMClass.halt)]
  | WeakVMClass.halt => []

theorem weakDispatcherObservationProjectedObserve_eq (s : WeakVMState) :
    (((toObservationMachine (m := weakDispatcherMachine)).observe s).map fun observation =>
      (observation.1, weakDispatcherClassOf observation.2)) =
        weakDispatcherProjectedObserveOfClass (weakDispatcherClassOf s) := by
  cases s <;> rfl

def weakDispatcherCongruence : WeakObservationalCongruence weakDispatcherMachine where
  Class := WeakVMClass
  classOf := weakDispatcherClassOf
  classes := [WeakVMClass.pushZero, WeakVMClass.pushNonzero, WeakVMClass.zeroResult,
    WeakVMClass.nonzeroResult, WeakVMClass.halt]
  class_mem := by
    intro s
    cases s with
    | entryZeroClean =>
        exact List.mem_cons_self _ _
    | entryZeroDirty =>
        exact List.mem_cons_self _ _
    | pushZeroHandler =>
        exact List.mem_cons_self _ _
    | entryNonzeroClean =>
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    | entryNonzeroDirty =>
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    | pushNonzeroHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    | jumpZeroHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    | addHandler =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    | halt =>
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
  representatives :=
    [ WeakVMState.entryZeroClean
    , WeakVMState.entryNonzeroClean
    , WeakVMState.jumpZeroHandler
    , WeakVMState.addHandler
    , WeakVMState.halt
    ]
  covers_class := by
    intro q _
    cases q with
    | pushZero =>
        exact ⟨WeakVMState.entryZeroClean, List.mem_cons_self _ _, rfl⟩
    | pushNonzero =>
        exact ⟨WeakVMState.entryNonzeroClean,
          List.mem_cons_of_mem _ (List.mem_cons_self _ _), rfl⟩
    | zeroResult =>
        exact ⟨WeakVMState.jumpZeroHandler,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)), rfl⟩
    | nonzeroResult =>
        exact ⟨WeakVMState.addHandler,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self _ _))), rfl⟩
    | halt =>
        exact ⟨WeakVMState.halt,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))), rfl⟩
  same_class_same_anchor := by
    intro s1 s2 hclass
    exact hclass
  observe_class_faithful := by
    intro s1 s2 hclass edge
    rw [weakDispatcherObservationProjectedObserve_eq,
      weakDispatcherObservationProjectedObserve_eq, hclass]

instance : DecidableEq weakDispatcherCongruence.Class := by
  change DecidableEq WeakVMClass
  infer_instance

theorem weakDispatcherProjectedObserve_eq (s : WeakVMState) :
    projectedObserve weakDispatcherCongruence s =
      weakDispatcherProjectedObserveOfClass (weakDispatcherCongruence.classOf s) := by
  change
    (((toObservationMachine (m := weakDispatcherMachine)).observe s).map fun observation =>
      (observation.1, weakDispatcherClassOf observation.2)) =
        weakDispatcherProjectedObserveOfClass (weakDispatcherClassOf s)
  exact weakDispatcherObservationProjectedObserve_eq s

end ObfuscationMath.Applied.VM.WeakDispatcherQuotient
