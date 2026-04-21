import ObfuscationMath.Core.ObservableQuotient
import ObfuscationMath.Theorems.ObservableBisimulationTrace

namespace ObfuscationMath.Theorems.ObservableQuotientMinimization

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableBisimulation
open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Theorems.ObservableBisimulationTrace

def quotientRelation
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g) : alpha -> q.Class -> Prop :=
  fun s cls => q.classOf s = cls

theorem quotient_relation_is_bisimulation
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class] :
    ObservableBisimulation g (quotientGraph q) (quotientRelation q) := by
  refine ObservableBisimulation.mk ?_ ?_
  · intro srcLeft srcRight act dstLeft hrel hedge
    have hquot :
        observableGraphHasEdge (quotientGraph q) srcRight act (q.classOf dstLeft) := by
      have hsem :
          semanticQuotientEdge q srcRight act (q.classOf dstLeft) := by
        exact ⟨srcLeft, dstLeft, hrel, hedge, rfl⟩
      exact (quotient_graph_exact q srcRight act (q.classOf dstLeft)).2 hsem
    exact ⟨q.classOf dstLeft, hquot, rfl⟩
  · intro srcLeft srcRight act dstRight hrel hedge
    have hsem :
        semanticQuotientEdge q srcRight act dstRight := by
      exact (quotient_graph_exact q srcRight act dstRight).1 hedge
    rcases hsem with ⟨witnessSrc, witnessDst, hwsrc, hwedge, hwdst⟩
    have hsame : q.classOf witnessSrc = q.classOf srcLeft := by
      exact hwsrc.trans hrel.symm
    have hmemWitness : List.Mem (act, dstRight) (projectedSuccessors q witnessSrc) := by
      exact (mem_projectedSuccessors_iff q witnessSrc act dstRight).2 ⟨witnessDst, hwedge, hwdst⟩
    have hmemLeft : List.Mem (act, dstRight) (projectedSuccessors q srcLeft) := by
      exact (q.edge_class_faithful hsame (act, dstRight)).1 hmemWitness
    rcases (mem_projectedSuccessors_iff q srcLeft act dstRight).1 hmemLeft with ⟨dstLeft, hedgeLeft, hclassLeft⟩
    exact ⟨dstLeft, hedgeLeft, hclassLeft⟩

theorem quotient_map_preserves_trace_language
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    (src : alpha) :
    traceEquivalentUnder g (quotientGraph q) src (q.classOf src) := by
  exact bisimilar_nodes_have_same_trace_language (quotient_relation_is_bisimulation q) rfl

theorem quotient_map_preserves_trace_membership
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {g : ObservableGraph alpha vis}
    (q : ObservableGraphQuotient g)
    [DecidableEq q.Class]
    (src : alpha)
    (trace : Trace vis) :
    graphAcceptsTrace g src trace <->
      graphAcceptsTrace (quotientGraph q) (q.classOf src) trace := by
  exact quotient_map_preserves_trace_language q src trace

end ObfuscationMath.Theorems.ObservableQuotientMinimization
