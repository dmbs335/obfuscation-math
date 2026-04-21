import ObfuscationMath.Core.Observation

namespace ObfuscationMath.Core.ObservableBisimulation

open ObfuscationMath.Core.Observation

def converseRelation {alpha beta : Type} (r : alpha -> beta -> Prop) : beta -> alpha -> Prop :=
  fun b a => r a b

structure ObservableBisimulation
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    (gLeft : ObservableGraph alpha vis)
    (gRight : ObservableGraph beta vis)
    (r : alpha -> beta -> Prop) : Prop where
  forth :
    forall {srcLeft srcRight act dstLeft},
      r srcLeft srcRight ->
      observableGraphHasEdge gLeft srcLeft act dstLeft ->
      Exists fun dstRight =>
        observableGraphHasEdge gRight srcRight act dstRight /\ r dstLeft dstRight
  back :
    forall {srcLeft srcRight act dstRight},
      r srcLeft srcRight ->
      observableGraphHasEdge gRight srcRight act dstRight ->
      Exists fun dstLeft =>
        observableGraphHasEdge gLeft srcLeft act dstLeft /\ r dstLeft dstRight

theorem converse_is_bisimulation
    {alpha beta vis : Type}
    [DecidableEq alpha]
    [DecidableEq beta]
    [DecidableEq vis]
    {gLeft : ObservableGraph alpha vis}
    {gRight : ObservableGraph beta vis}
    {r : alpha -> beta -> Prop}
    (b : ObservableBisimulation gLeft gRight r) :
    ObservableBisimulation gRight gLeft (converseRelation r) where
  forth := by
    intro srcRight srcLeft act dstRight hrel hedge
    exact b.back hrel hedge
  back := by
    intro srcRight srcLeft act dstLeft hrel hedge
    exact b.forth hrel hedge

end ObfuscationMath.Core.ObservableBisimulation
