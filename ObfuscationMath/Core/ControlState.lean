namespace ObfuscationMath.Core.ControlState

structure ControlState (Block AbstractState : Type) where
  block : Block
  abstract : AbstractState
deriving Repr, DecidableEq

def allControlStates (blocks : List Block) (abstractStates : List AbstractState) :
    List (ControlState Block AbstractState) :=
  blocks.bind fun b => abstractStates.map fun a => { block := b, abstract := a }

theorem mem_allControlStates
    {Block AbstractState : Type}
    {blocks : List Block}
    {abstractStates : List AbstractState}
    {b : Block}
    {a : AbstractState}
    (hb : b ∈ blocks)
    (ha : a ∈ abstractStates) :
    { block := b, abstract := a } ∈ allControlStates blocks abstractStates := by
  simp [allControlStates, hb, ha]

end ObfuscationMath.Core.ControlState
