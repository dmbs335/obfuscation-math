namespace ObfuscationMath.Core.CFG

abbrev Edge (alpha : Type) := alpha × alpha
abbrev Graph (alpha : Type) := List (Edge alpha)

def insertUnique [DecidableEq alpha] (x : alpha) (xs : List alpha) : List alpha :=
  if x ∈ xs then xs else x :: xs

def unionUnique [DecidableEq alpha] (xs ys : List alpha) : List alpha :=
  ys.foldl (fun acc x => insertUnique x acc) xs

def graphHasEdge [DecidableEq alpha] (g : Graph alpha) (src dst : alpha) : Prop :=
  (src, dst) ∈ g

def explore [DecidableEq alpha] (succ : alpha -> List alpha) :
    Nat -> List alpha -> List alpha -> List alpha
  | 0, frontier, visited => unionUnique visited frontier
  | fuel + 1, frontier, visited =>
      let visited' := unionUnique visited frontier
      let next := frontier.bind succ
      let frontier' := next.filter fun x => x ∉ visited'
      explore succ fuel frontier' visited'

def reachableClosure [DecidableEq alpha] (succ : alpha -> List alpha) (fuel : Nat)
    (starts : List alpha) : List alpha :=
  explore succ fuel starts []

theorem reachableClosure_terminates [DecidableEq alpha] (succ : alpha -> List alpha)
    (fuel : Nat) (starts : List alpha) :
    Exists fun result => reachableClosure succ fuel starts = result := by
  exact ⟨reachableClosure succ fuel starts, rfl⟩

end ObfuscationMath.Core.CFG
