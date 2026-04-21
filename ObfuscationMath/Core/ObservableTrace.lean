import ObfuscationMath.Core.Trace
import ObfuscationMath.Core.Observation
import ObfuscationMath.Core.ObservationalCongruence

namespace ObfuscationMath.Core.ObservableTrace

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservationalCongruence

def graphTrace [DecidableEq alpha] [DecidableEq vis] (g : ObservableGraph alpha vis) :
    alpha -> Trace vis -> alpha -> Prop
  | src, [], dst => src = dst
  | src, act :: rest, dst =>
      Exists fun mid =>
        observableGraphHasEdge g src act mid /\ graphTrace g mid rest dst

def semanticTrace {m : ObservationMachine} (c : ObservationalCongruence m) :
    c.Class -> Trace m.Visible -> c.Class -> Prop
  | src, [], dst => src = dst
  | src, act :: rest, dst =>
      Exists fun mid =>
        semanticObservableEdge c src act mid /\ semanticTrace c mid rest dst

def graphAcceptsTrace [DecidableEq alpha] [DecidableEq vis]
    (g : ObservableGraph alpha vis) (src : alpha) (trace : Trace vis) : Prop :=
  Exists fun dst => graphTrace g src trace dst

def semanticAcceptsTrace {m : ObservationMachine} (c : ObservationalCongruence m)
    (src : c.Class) (trace : Trace m.Visible) : Prop :=
  Exists fun dst => semanticTrace c src trace dst

end ObfuscationMath.Core.ObservableTrace
