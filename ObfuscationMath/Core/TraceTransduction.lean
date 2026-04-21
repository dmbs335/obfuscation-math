import ObfuscationMath.Core.Trace

namespace ObfuscationMath.Core.TraceTransduction

open ObfuscationMath.Core.Trace

structure DeterministicTransducer (state input output : Type) where
  init : state
  step : state -> input -> Prod state (Trace output)

def runFrom
    {state input output : Type}
    (t : DeterministicTransducer state input output) :
    state -> Trace input -> Prod state (Trace output)
  | s, [] => (s, [])
  | s, act :: rest =>
      let first := t.step s act
      let tail := runFrom t first.1 rest
      (tail.1, first.2 ++ tail.2)

def run
    {state input output : Type}
    (t : DeterministicTransducer state input output)
    (trace : Trace input) : Trace output :=
  (runFrom t t.init trace).2

theorem runFrom_append
    {state input output : Type}
    (t : DeterministicTransducer state input output)
    (s : state)
    (xs ys : Trace input) :
    runFrom t s (xs ++ ys) =
      let left := runFrom t s xs
      let right := runFrom t left.1 ys
      (right.1, left.2 ++ right.2) := by
  induction xs generalizing s with
  | nil =>
      simp [runFrom]
  | cons act rest ih =>
      cases t.step s act
      simp [runFrom]
      rw [ih]
      constructor
      · rfl
      · simp [List.append_assoc]

def compose
    {state1 state2 input mid output : Type}
    (ab : DeterministicTransducer state1 input mid)
    (bc : DeterministicTransducer state2 mid output) :
    DeterministicTransducer (Prod state1 state2) input output where
  init := (ab.init, bc.init)
  step := fun state act =>
    let first := ab.step state.1 act
    let second := runFrom bc state.2 first.2
    ((first.1, second.1), second.2)

theorem runFrom_compose_output
    {state1 state2 input mid output : Type}
    (ab : DeterministicTransducer state1 input mid)
    (bc : DeterministicTransducer state2 mid output)
    (s1 : state1)
    (s2 : state2)
    (trace : Trace input) :
    (runFrom (compose ab bc) (s1, s2) trace).2 =
      (runFrom bc s2 (runFrom ab s1 trace).2).2 := by
  induction trace generalizing s1 s2 with
  | nil =>
      simp [runFrom, compose]
  | cons act rest ih =>
      cases hfirst : ab.step s1 act with
      | mk s1' out1 =>
          simp [runFrom, compose, hfirst]
          have ih' :
              (runFrom (compose ab bc) (s1', (runFrom bc s2 out1).1) rest).2 =
                (runFrom bc (runFrom bc s2 out1).1 (runFrom ab s1' rest).2).2 := by
            simpa [compose] using ih s1' ((runFrom bc s2 out1).1)
          calc
            (runFrom bc s2 out1).2 ++
                (runFrom (compose ab bc) (s1', (runFrom bc s2 out1).1) rest).2
              =
                (runFrom bc s2 out1).2 ++
                  (runFrom bc (runFrom bc s2 out1).1 (runFrom ab s1' rest).2).2 := by
                    exact congrArg (fun tail => (runFrom bc s2 out1).2 ++ tail) ih'
            _ = (runFrom bc s2 (out1 ++ (runFrom ab s1' rest).2)).2 := by
                  exact
                    (congrArg Prod.snd
                      (runFrom_append bc s2 out1 (runFrom ab s1' rest).2)).symm

theorem run_compose
    {state1 state2 input mid output : Type}
    (ab : DeterministicTransducer state1 input mid)
    (bc : DeterministicTransducer state2 mid output)
    (trace : Trace input) :
    run (compose ab bc) trace = run bc (run ab trace) := by
  unfold run
  simpa using runFrom_compose_output ab bc ab.init bc.init trace

end ObfuscationMath.Core.TraceTransduction
