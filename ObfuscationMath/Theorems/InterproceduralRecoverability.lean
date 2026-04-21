import ObfuscationMath.Core.InterproceduralMachine
import ObfuscationMath.Core.Abstraction
import ObfuscationMath.Theorems.Recoverability

namespace ObfuscationMath.Theorems.InterproceduralRecoverability

open ObfuscationMath.Core.InterproceduralMachine
open ObfuscationMath.Core.Abstraction
open ObfuscationMath.Theorems.Recoverability

abbrev InterproceduralAbstraction (m : InterproceduralMachine) :=
  Abstraction (toMachine m)

abbrev globalCfgRecoverable
    {m : InterproceduralMachine}
    (a : InterproceduralAbstraction m)
    [DecidableEq m.Point]
    [DecidableEq a.AbstractState] : Prop :=
  cfgRecoverable a

theorem finite_call_context_faithful_abstraction_implies_global_cfg_recoverable
    {m : InterproceduralMachine}
    (a : InterproceduralAbstraction m)
    [DecidableEq m.Point]
    [DecidableEq a.AbstractState] :
    globalCfgRecoverable a := by
  exact finite_control_faithful_abstraction_implies_cfg_recoverable a

def reachableGlobalControls
    {m : InterproceduralMachine}
    (a : InterproceduralAbstraction m)
    [DecidableEq m.Point]
    [DecidableEq a.AbstractState] :=
  reachableControls a

def reachableGlobalGraph
    {m : InterproceduralMachine}
    (a : InterproceduralAbstraction m)
    [DecidableEq m.Point]
    [DecidableEq a.AbstractState] :=
  reachableGraph a

theorem reachable_global_exploration_terminates
    {m : InterproceduralMachine}
    (a : InterproceduralAbstraction m)
    [DecidableEq m.Point]
    [DecidableEq a.AbstractState] :
    Exists fun nodes => reachableGlobalControls a = nodes := by
  exact reachable_exploration_terminates a

end ObfuscationMath.Theorems.InterproceduralRecoverability
