import ObfuscationMath.Core.ObservableMinimization

namespace ObfuscationMath.Core.ObservableHopcroftMinimization

open ObfuscationMath.Core.ObservableMinimization

inductive SmallerHalfChargeTrace : Nat -> List Nat -> Prop
  | singleton {n : Nat} :
      0 < n ->
      SmallerHalfChargeTrace n [n]
  | step {n m : Nat} {tail : List Nat} :
      0 < n ->
      0 < m ->
      m ≤ n / 2 ->
      SmallerHalfChargeTrace m tail ->
      SmallerHalfChargeTrace n (n :: tail)

def chargeTraceCost (trace : List Nat) : Nat :=
  trace.length

def totalChargeCost : List (List Nat) -> Nat
  | [] => 0
  | trace :: rest => chargeTraceCost trace + totalChargeCost rest

structure HopcroftWorklistWitness where
  stateCount : Nat
  edgeChargeTraces : List (List Nat)
  trace_bounded :
    forall trace,
      List.Mem trace edgeChargeTraces ->
        Exists fun start =>
          SmallerHalfChargeTrace start trace /\
          start ≤ stateCount

def hopcroftChargeBudget (w : HopcroftWorklistWitness) : Nat :=
  w.stateCount.log2 + 1

end ObfuscationMath.Core.ObservableHopcroftMinimization
