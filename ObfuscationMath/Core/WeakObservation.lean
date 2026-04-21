import ObfuscationMath.Core.CFG
import ObfuscationMath.Core.Observation

namespace ObfuscationMath.Core.WeakObservation

open ObfuscationMath.Core.CFG
open ObfuscationMath.Core.Observation

abbrev WeakLabel (vis : Type) := Option vis
abbrev WeakEdge (vis state : Type) := Prod (WeakLabel vis) state

structure WeakStepMachine where
  ConcreteState : Type
  Visible : Type
  Anchor : Type
  initial : ConcreteState
  step : ConcreteState -> List (WeakEdge Visible ConcreteState)
  anchor : ConcreteState -> Anchor
  anchors : List Anchor
  anchor_mem : forall s, List.Mem (anchor s) anchors
  states : List ConcreteState
  state_mem : forall s, List.Mem s states

theorem anchor_mem_anchors {m : WeakStepMachine} (s : m.ConcreteState) :
    List.Mem (m.anchor s) m.anchors :=
  m.anchor_mem s

theorem state_mem_states {m : WeakStepMachine} (s : m.ConcreteState) :
    List.Mem s m.states :=
  m.state_mem s

def tauSuccessors {m : WeakStepMachine} (s : m.ConcreteState) : List m.ConcreteState :=
  (m.step s).filterMap fun edge =>
    match edge.1 with
    | none => some edge.2
    | some _ => none

def visibleSuccessors {m : WeakStepMachine} (s : m.ConcreteState) :
    List (Prod m.Visible m.ConcreteState) :=
  (m.step s).filterMap fun edge =>
    match edge.1 with
    | none => none
    | some act => some (act, edge.2)

def tauClosure {m : WeakStepMachine} [DecidableEq m.ConcreteState]
    (starts : List m.ConcreteState) : List m.ConcreteState :=
  reachableClosure (tauSuccessors (m := m)) m.states.length starts

theorem tau_closure_terminates {m : WeakStepMachine} [DecidableEq m.ConcreteState]
    (starts : List m.ConcreteState) :
    Exists fun nodes => tauClosure (m := m) starts = nodes := by
  exact reachableClosure_terminates (tauSuccessors (m := m)) m.states.length starts

def weakObserve {m : WeakStepMachine} [DecidableEq m.ConcreteState]
    (s : m.ConcreteState) : List (Prod m.Visible m.ConcreteState) :=
  let pres := tauClosure (m := m) [s]
  pres.bind fun mid =>
    (visibleSuccessors (m := m) mid).bind fun edge =>
      (tauClosure (m := m) [edge.2]).map fun post => (edge.1, post)

def toObservationMachine {m : WeakStepMachine} [DecidableEq m.ConcreteState] :
    ObservationMachine where
  ConcreteState := m.ConcreteState
  Visible := m.Visible
  Anchor := m.Anchor
  initial := m.initial
  observe := weakObserve (m := m)
  anchor := m.anchor
  anchors := m.anchors
  anchor_mem := m.anchor_mem

end ObfuscationMath.Core.WeakObservation
