import ObfuscationMath.Core.Observation

namespace ObfuscationMath.Core.OracleObservation

abbrev OracleStep (vis loc oracle : Type) := Prod vis (Prod loc oracle)

structure OracleObservationMachine where
  LocalState : Type
  Oracle : Type
  Visible : Type
  Anchor : Type
  initialLocal : LocalState
  initialOracle : Oracle
  observe : LocalState -> Oracle -> List (OracleStep Visible LocalState Oracle)
  anchor : LocalState -> Anchor
  anchors : List Anchor
  anchor_mem : forall s, List.Mem (anchor s) anchors

def oracleState {m : OracleObservationMachine}
    (loc : m.LocalState) (oracle : m.Oracle) : Prod m.LocalState m.Oracle :=
  (loc, oracle)

def toObservationMachine (m : OracleObservationMachine) :
    ObfuscationMath.Core.Observation.ObservationMachine where
  ConcreteState := Prod m.LocalState m.Oracle
  Visible := m.Visible
  Anchor := m.Anchor
  initial := oracleState m.initialLocal m.initialOracle
  observe state :=
    (m.observe state.1 state.2).map fun observation =>
      (observation.1, oracleState observation.2.1 observation.2.2)
  anchor state := m.anchor state.1
  anchors := m.anchors
  anchor_mem := by
    intro state
    exact m.anchor_mem state.1

theorem anchor_oracleState
    {m : OracleObservationMachine}
    (loc : m.LocalState) (oracle : m.Oracle) :
    (toObservationMachine m).anchor (oracleState loc oracle) = m.anchor loc := rfl

theorem observe_oracleState
    {m : OracleObservationMachine}
    (loc : m.LocalState) (oracle : m.Oracle) :
    (toObservationMachine m).observe (oracleState loc oracle) =
      (m.observe loc oracle).map fun observation =>
        (observation.1, oracleState observation.2.1 observation.2.2) := rfl

end ObfuscationMath.Core.OracleObservation
