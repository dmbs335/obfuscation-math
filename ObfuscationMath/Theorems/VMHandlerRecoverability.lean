import ObfuscationMath.Core.HandlerMachine
import ObfuscationMath.Core.Abstraction
import ObfuscationMath.Theorems.Recoverability

namespace ObfuscationMath.Theorems.VMHandlerRecoverability

open ObfuscationMath.Core.HandlerMachine
open ObfuscationMath.Core.Abstraction
open ObfuscationMath.Theorems.Recoverability

abbrev HandlerAbstraction (m : HandlerMachine) := Abstraction (toMachine m)

abbrev handlerCfgRecoverable
    {m : HandlerMachine}
    (a : HandlerAbstraction m)
    [DecidableEq m.Handler]
    [DecidableEq a.AbstractState] : Prop :=
  cfgRecoverable a

theorem finite_handler_control_faithful_abstraction_implies_handler_cfg_recoverable
    {m : HandlerMachine}
    (a : HandlerAbstraction m)
    [DecidableEq m.Handler]
    [DecidableEq a.AbstractState] :
    handlerCfgRecoverable a := by
  exact finite_control_faithful_abstraction_implies_cfg_recoverable a

def reachableHandlerControls
    {m : HandlerMachine}
    (a : HandlerAbstraction m)
    [DecidableEq m.Handler]
    [DecidableEq a.AbstractState] :=
  reachableControls a

def reachableHandlerGraph
    {m : HandlerMachine}
    (a : HandlerAbstraction m)
    [DecidableEq m.Handler]
    [DecidableEq a.AbstractState] :=
  reachableGraph a

theorem reachable_handler_exploration_terminates
    {m : HandlerMachine}
    (a : HandlerAbstraction m)
    [DecidableEq m.Handler]
    [DecidableEq a.AbstractState] :
    Exists fun nodes => reachableHandlerControls a = nodes := by
  exact reachable_exploration_terminates a

end ObfuscationMath.Theorems.VMHandlerRecoverability
