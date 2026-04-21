namespace ObfuscationMath.Core.Machine

structure Machine where
  ConcreteState : Type
  Block : Type
  initial : ConcreteState
  step : ConcreteState -> Option ConcreteState
  block : ConcreteState -> Block
  blocks : List Block
  block_mem : forall s, block s ∈ blocks

theorem step_deterministic {m : Machine} {s t u : m.ConcreteState} :
    m.step s = some t -> m.step s = some u -> t = u := by
  intro h1 h2
  have h : some t = some u := h1.symm.trans h2
  cases h
  rfl

end ObfuscationMath.Core.Machine
