import ObfuscationMath.Core.CoinductiveTrace

namespace ObfuscationMath.Core.ObservableSystem

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.CoinductiveTrace

structure ObservableSystem (alpha vis : Type) where
  step : alpha -> vis -> alpha -> Prop

def systemTrace
    {alpha vis : Type}
    (sys : ObservableSystem alpha vis) :
    alpha -> Trace vis -> alpha -> Prop
  | src, [], dst => src = dst
  | src, act :: rest, dst =>
      Exists fun mid =>
        sys.step src act mid /\ systemTrace sys mid rest dst

def systemAcceptsTrace
    {alpha vis : Type}
    (sys : ObservableSystem alpha vis)
    (src : alpha)
    (trace : Trace vis) : Prop :=
  Exists fun dst => systemTrace sys src trace dst

def systemAcceptsCoTracePrefixes
    {alpha vis : Type}
    (sys : ObservableSystem alpha vis)
    (src : alpha)
    (trace : CoTrace vis) : Prop :=
  forall n, systemAcceptsTrace sys src (cotracePrefix n trace)

def traceEquivalentUnderSystem
    {alpha beta vis : Type}
    (sysLeft : ObservableSystem alpha vis)
    (sysRight : ObservableSystem beta vis)
    (srcLeft : alpha)
    (srcRight : beta) : Prop :=
  forall trace,
    systemAcceptsTrace sysLeft srcLeft trace <->
      systemAcceptsTrace sysRight srcRight trace

def coTraceEquivalentUnderSystem
    {alpha beta vis : Type}
    (sysLeft : ObservableSystem alpha vis)
    (sysRight : ObservableSystem beta vis)
    (srcLeft : alpha)
    (srcRight : beta) : Prop :=
  forall trace,
    systemAcceptsCoTracePrefixes sysLeft srcLeft trace <->
      systemAcceptsCoTracePrefixes sysRight srcRight trace

end ObfuscationMath.Core.ObservableSystem
