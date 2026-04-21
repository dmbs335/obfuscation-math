import ObfuscationMath.Core.KAT
import ObfuscationMath.Theorems.ObservationFunctionJustification

namespace ObfuscationMath.Theorems.KATRewriteCorrectness

open ObfuscationMath.Core.KAT
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservationClassifier
open ObfuscationMath.Theorems.ObservationFunctionJustification

def projectedObservationKATModel
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState] :
    KatModel m.ConcreteState m.SemanticState m.Visible where
  testSem q s := m.project s = q
  atomSem act src dst := List.Mem (act, m.project dst) (projectedWeakObserve (m := m) src)

def semanticProjectionKATModel
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState]
    (p : ObservationPolicy m) :
    KatModel m.ConcreteState m.SemanticState m.Visible where
  testSem q s := m.project s = q
  atomSem act src dst :=
    observableGraphHasEdge p.semanticGraph (m.project src) act (m.project dst)

theorem projected_observation_atom_exact
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState]
    (p : ObservationPolicy m)
    (src dst : m.ConcreteState)
    (act : m.Visible) :
    (projectedObservationKATModel (m := m)).atomSem act src dst <->
      (semanticProjectionKATModel (m := m) p).atomSem act src dst := by
  change List.Mem (act, m.project dst) (projectedWeakObserve (m := m) src) <->
    observableGraphHasEdge p.semanticGraph (m.project src) act (m.project dst)
  exact observation_function_justified_by_policy p src act (m.project dst)

theorem projected_observation_kat_exact
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState]
    (p : ObservationPolicy m)
    (expr : KatExpr m.SemanticState m.Visible)
    (src dst : m.ConcreteState) :
    KatHolds (projectedObservationKATModel (m := m)) expr src dst <->
      KatHolds (semanticProjectionKATModel (m := m) p) expr src dst := by
  apply katHolds_congr
  · intro q s
    rfl
  · intro act s u
    exact projected_observation_atom_exact p s u act

theorem guarded_observation_rewrite_exact
    {m : ClassifiedStepMachine}
    [DecidableEq m.ConcreteState]
    [DecidableEq m.Visible]
    [DecidableEq m.SemanticState]
    (p : ObservationPolicy m)
    (srcTest dstTest : m.SemanticState)
    (act : m.Visible)
    (src dst : m.ConcreteState) :
    KatHolds (projectedObservationKATModel (m := m))
      (guardedAtom srcTest act dstTest) src dst <->
      KatHolds (semanticProjectionKATModel (m := m) p)
        (guardedAtom srcTest act dstTest) src dst := by
  exact projected_observation_kat_exact p _ src dst

end ObfuscationMath.Theorems.KATRewriteCorrectness
