import ObfuscationMath.Core.Machine

namespace ObfuscationMath.Core.InterproceduralMachine

open ObfuscationMath.Core.Machine

structure InterproceduralMachine where
  ConcreteState : Type
  Point : Type
  Frame : Type
  initial : ConcreteState
  step : ConcreteState -> Option ConcreteState
  currentPoint : ConcreteState -> Point
  callStack : ConcreteState -> List Frame
  points : List Point
  point_mem : forall s, currentPoint s ∈ points

theorem currentPoint_mem_points {m : InterproceduralMachine} (s : m.ConcreteState) :
    m.currentPoint s ∈ m.points :=
  m.point_mem s

def toMachine (m : InterproceduralMachine) : Machine where
  ConcreteState := m.ConcreteState
  Block := m.Point
  initial := m.initial
  step := m.step
  block := m.currentPoint
  blocks := m.points
  block_mem := m.point_mem

end ObfuscationMath.Core.InterproceduralMachine
