import ObfuscationMath.Core.Trace

namespace ObfuscationMath.Core.CoinductiveTrace

open ObfuscationMath.Core.Trace

abbrev CoTrace (alpha : Type) := Nat -> alpha

def cotracePrefix
    {alpha : Type} :
    Nat -> CoTrace alpha -> Trace alpha
  | 0, _ => []
  | n + 1, trace => cotracePrefix n trace ++ [trace n]

theorem cotracePrefix_zero
    {alpha : Type}
    (trace : CoTrace alpha) :
    cotracePrefix 0 trace = [] := rfl

theorem cotracePrefix_succ
    {alpha : Type}
    (n : Nat)
    (trace : CoTrace alpha) :
    cotracePrefix (n + 1) trace = cotracePrefix n trace ++ [trace n] := rfl

theorem cotracePrefix_length
    {alpha : Type}
    (n : Nat)
    (trace : CoTrace alpha) :
    (cotracePrefix n trace).length = n := by
  induction n with
  | zero =>
      simp [cotracePrefix]
  | succ n ih =>
      simp [cotracePrefix, ih]

end ObfuscationMath.Core.CoinductiveTrace
