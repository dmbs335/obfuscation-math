import ObfuscationMath.Core.Machine

namespace ObfuscationMath.Core.HandlerMachine

open ObfuscationMath.Core.Machine

structure HandlerMachine where
  ConcreteState : Type
  Handler : Type
  initial : ConcreteState
  step : ConcreteState -> Option ConcreteState
  currentHandler : ConcreteState -> Handler
  handlers : List Handler
  handler_mem : forall s, currentHandler s ∈ handlers

theorem currentHandler_mem_handlers {m : HandlerMachine} (s : m.ConcreteState) :
    m.currentHandler s ∈ m.handlers :=
  m.handler_mem s

def toMachine (m : HandlerMachine) : Machine where
  ConcreteState := m.ConcreteState
  Block := m.Handler
  initial := m.initial
  step := m.step
  block := m.currentHandler
  blocks := m.handlers
  block_mem := m.handler_mem

end ObfuscationMath.Core.HandlerMachine
