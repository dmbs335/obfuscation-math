import ObfuscationMath.Core.ObservableSystem

namespace ObfuscationMath.Core.ObservableSystemBisimulation

open ObfuscationMath.Core.ObservableSystem

structure ObservableSystemBisimulation
    {alpha beta vis : Type}
    (sysLeft : ObservableSystem alpha vis)
    (sysRight : ObservableSystem beta vis)
    (r : alpha -> beta -> Prop) : Prop where
  forth :
    forall {srcLeft srcRight act dstLeft},
      r srcLeft srcRight ->
      sysLeft.step srcLeft act dstLeft ->
      Exists fun dstRight =>
        sysRight.step srcRight act dstRight /\ r dstLeft dstRight
  back :
    forall {srcLeft srcRight act dstRight},
      r srcLeft srcRight ->
      sysRight.step srcRight act dstRight ->
      Exists fun dstLeft =>
        sysLeft.step srcLeft act dstLeft /\ r dstLeft dstRight

end ObfuscationMath.Core.ObservableSystemBisimulation
