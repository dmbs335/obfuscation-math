import ObfuscationMath.Core.KAT
import ObfuscationMath.Applied.VM.WeakDispatcherQuotient

namespace ObfuscationMath.Examples.WeakDispatcherKATToy

open ObfuscationMath.Core.KAT
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.WeakObservation
open ObfuscationMath.Applied.VM.WeakDispatcherQuotient

def weakDispatcherObservedPairs (src : WeakVMState) :
    List (Prod WeakVMVisible WeakVMClass) :=
  (((toObservationMachine (m := weakDispatcherMachine)).observe src).map fun observation =>
    (observation.1, weakDispatcherClassOf observation.2))

def weakDispatcherObservedKATModel :
    KatModel WeakVMState WeakVMClass WeakVMVisible where
  testSem q s := weakDispatcherClassOf s = q
  atomSem act src dst :=
    List.Mem (act, weakDispatcherClassOf dst) (weakDispatcherObservedPairs src)

def weakDispatcherSemanticKATModel :
    KatModel WeakVMState WeakVMClass WeakVMVisible where
  testSem q s := weakDispatcherClassOf s = q
  atomSem act src dst :=
    List.Mem (act, weakDispatcherClassOf dst)
      (weakDispatcherProjectedObserveOfClass (weakDispatcherClassOf src))

theorem weakDispatcher_atom_exact
    (src dst : WeakVMState)
    (act : WeakVMVisible) :
    (weakDispatcherObservedKATModel).atomSem act src dst <->
      (weakDispatcherSemanticKATModel).atomSem act src dst := by
  unfold weakDispatcherObservedKATModel weakDispatcherSemanticKATModel
  unfold weakDispatcherObservedPairs
  simpa using
    congrArg
      (fun observations =>
        List.Mem (act, weakDispatcherClassOf dst) observations)
      (weakDispatcherObservationProjectedObserve_eq src)

theorem weakDispatcher_kat_exact
    (expr : KatExpr WeakVMClass WeakVMVisible)
    (src dst : WeakVMState) :
    KatHolds weakDispatcherObservedKATModel expr src dst <->
      KatHolds weakDispatcherSemanticKATModel expr src dst := by
  apply katHolds_congr
  · intro q s
    rfl
  · intro act s u
    exact weakDispatcher_atom_exact s u act

example :
    KatHolds weakDispatcherObservedKATModel
      (guardedAtom WeakVMClass.pushZero WeakVMVisible.pushLit WeakVMClass.zeroResult)
      WeakVMState.entryZeroClean WeakVMState.jumpZeroHandler := by
  apply (weakDispatcher_kat_exact
    (guardedAtom WeakVMClass.pushZero WeakVMVisible.pushLit WeakVMClass.zeroResult)
    WeakVMState.entryZeroClean WeakVMState.jumpZeroHandler).mpr
  refine KatHolds.seq (mid := WeakVMState.entryZeroClean) ?_
    (KatHolds.seq (mid := WeakVMState.jumpZeroHandler) ?_ ?_)
  · exact KatHolds.test rfl
  · exact KatHolds.atom (List.mem_cons_self _ _)
  · exact KatHolds.test rfl

example :
    KatHolds weakDispatcherSemanticKATModel
      (guardedAtom WeakVMClass.zeroResult WeakVMVisible.jumpZero WeakVMClass.halt)
      WeakVMState.jumpZeroHandler WeakVMState.halt := by
  refine KatHolds.seq (mid := WeakVMState.jumpZeroHandler) ?_
    (KatHolds.seq (mid := WeakVMState.halt) ?_ ?_)
  · exact KatHolds.test rfl
  · exact KatHolds.atom (List.mem_cons_self _ _)
  · exact KatHolds.test rfl

end ObfuscationMath.Examples.WeakDispatcherKATToy
