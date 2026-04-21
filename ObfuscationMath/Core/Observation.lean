namespace ObfuscationMath.Core.Observation

structure ObservationMachine where
  ConcreteState : Type
  Visible : Type
  Anchor : Type
  initial : ConcreteState
  observe : ConcreteState -> List (Prod Visible ConcreteState)
  anchor : ConcreteState -> Anchor
  anchors : List Anchor
  anchor_mem : forall s, List.Mem (anchor s) anchors

theorem anchor_mem_anchors {m : ObservationMachine} (s : m.ConcreteState) :
    List.Mem (m.anchor s) m.anchors :=
  m.anchor_mem s

abbrev ObservableEdge (alpha vis : Type) := Prod alpha (Prod vis alpha)
abbrev ObservableGraph (alpha vis : Type) := List (ObservableEdge alpha vis)

def observableGraphHasEdge [DecidableEq alpha] [DecidableEq vis]
    (g : ObservableGraph alpha vis) (src : alpha) (act : vis) (dst : alpha) : Prop :=
  List.Mem (src, (act, dst)) g

end ObfuscationMath.Core.Observation
