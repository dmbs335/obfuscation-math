import ObfuscationMath.Core.HandlerMachine
import ObfuscationMath.Core.Abstraction
import ObfuscationMath.Theorems.VMHandlerRecoverability

namespace ObfuscationMath.Applied.VM.HandlerLevelLTS

open ObfuscationMath.Core.ControlState
open ObfuscationMath.Core.Abstraction
open ObfuscationMath.Core.HandlerMachine
open ObfuscationMath.Core.CFG
open ObfuscationMath.Theorems.Recoverability
open ObfuscationMath.Theorems.VMHandlerRecoverability

inductive HostBlock where
  | dispatchLoop
  | halt
deriving DecidableEq, Repr

inductive VMHandler where
  | pushLit
  | jumpZero
  | add
  | halt
deriving DecidableEq, Repr

inductive BranchTag where
  | zero
  | nonzero
  | jump
  | add
  | halt
deriving DecidableEq, Repr

inductive InterpreterState where
  | pushZero
  | pushNonzero
  | jumpZero
  | add
  | halt
deriving DecidableEq, Repr

def interpreterStep : InterpreterState -> Option InterpreterState
  | InterpreterState.pushZero => some InterpreterState.jumpZero
  | InterpreterState.pushNonzero => some InterpreterState.add
  | InterpreterState.jumpZero => some InterpreterState.halt
  | InterpreterState.add => some InterpreterState.halt
  | InterpreterState.halt => none

def hostBasicBlock : InterpreterState -> HostBlock
  | InterpreterState.halt => HostBlock.halt
  | _ => HostBlock.dispatchLoop

def currentHandler : InterpreterState -> VMHandler
  | InterpreterState.pushZero => VMHandler.pushLit
  | InterpreterState.pushNonzero => VMHandler.pushLit
  | InterpreterState.jumpZero => VMHandler.jumpZero
  | InterpreterState.add => VMHandler.add
  | InterpreterState.halt => VMHandler.halt

def branchTag : InterpreterState -> BranchTag
  | InterpreterState.pushZero => BranchTag.zero
  | InterpreterState.pushNonzero => BranchTag.nonzero
  | InterpreterState.jumpZero => BranchTag.jump
  | InterpreterState.add => BranchTag.add
  | InterpreterState.halt => BranchTag.halt

def interpreterStates : List InterpreterState :=
  [ InterpreterState.pushZero
  , InterpreterState.pushNonzero
  , InterpreterState.jumpZero
  , InterpreterState.add
  , InterpreterState.halt
  ]

theorem interpreterState_mem (s : InterpreterState) :
    s ∈ interpreterStates := by
  cases s <;> simp [interpreterStates]

def hostBlockSemanticEdge (src dst : HostBlock) : Prop :=
  Exists fun s =>
    Exists fun t =>
      hostBasicBlock s = src /\
      interpreterStep s = some t /\
      hostBasicBlock t = dst

theorem host_basic_block_graph_has_self_edge :
    hostBlockSemanticEdge HostBlock.dispatchLoop HostBlock.dispatchLoop := by
  exact
    ⟨InterpreterState.pushZero, InterpreterState.jumpZero, rfl, rfl, rfl⟩

theorem host_basic_block_graph_has_halt_edge :
    hostBlockSemanticEdge HostBlock.dispatchLoop HostBlock.halt := by
  exact
    ⟨InterpreterState.jumpZero, InterpreterState.halt, rfl, rfl, rfl⟩

theorem host_basic_blocks_merge_jumpZero_and_add :
    hostBasicBlock InterpreterState.jumpZero = hostBasicBlock InterpreterState.add := by
  rfl

def handlerMachine : HandlerMachine where
  ConcreteState := InterpreterState
  Handler := VMHandler
  initial := InterpreterState.pushZero
  step := interpreterStep
  currentHandler := currentHandler
  handlers := [VMHandler.pushLit, VMHandler.jumpZero, VMHandler.add, VMHandler.halt]
  handler_mem := by
    intro s
    cases s <;> simp [currentHandler]

instance : DecidableEq handlerMachine.Handler := by
  change DecidableEq VMHandler
  infer_instance

def handlerBranchAbstraction : HandlerAbstraction handlerMachine where
  AbstractState := BranchTag
  abstract := branchTag
  abstractStates := [BranchTag.zero, BranchTag.nonzero, BranchTag.jump, BranchTag.add, BranchTag.halt]
  abstract_mem := by
    intro s
    cases s <;> simp [branchTag]
  representatives := interpreterStates
  covers_control := by
    intro c hc
    rcases hc with ⟨s, hs⟩
    exact ⟨s, interpreterState_mem s, hs⟩
  control_faithful := by
    intro s1 s2 hcontrol
    cases s1 <;> cases s2 <;>
      simp [ObfuscationMath.Core.Abstraction.control, branchTag, currentHandler,
        interpreterStep] at hcontrol ⊢

instance : DecidableEq (toMachine handlerMachine).Block := by
  change DecidableEq VMHandler
  infer_instance

instance : DecidableEq handlerBranchAbstraction.AbstractState := by
  change DecidableEq BranchTag
  infer_instance

def pushZeroHandlerControl : ControlState VMHandler BranchTag :=
  ObfuscationMath.Core.Abstraction.control
    (m := toMachine handlerMachine)
    branchTag
    InterpreterState.pushZero

def pushNonzeroHandlerControl : ControlState VMHandler BranchTag :=
  ObfuscationMath.Core.Abstraction.control
    (m := toMachine handlerMachine)
    branchTag
    InterpreterState.pushNonzero

def jumpZeroHandlerControl : ControlState VMHandler BranchTag :=
  ObfuscationMath.Core.Abstraction.control
    (m := toMachine handlerMachine)
    branchTag
    InterpreterState.jumpZero

def addHandlerControl : ControlState VMHandler BranchTag :=
  ObfuscationMath.Core.Abstraction.control
    (m := toMachine handlerMachine)
    branchTag
    InterpreterState.add

def handlerHaltControl : ControlState VMHandler BranchTag :=
  ObfuscationMath.Core.Abstraction.control
    (m := toMachine handlerMachine)
    branchTag
    InterpreterState.halt

theorem handler_level_recovery_separates_push_variants :
    pushZeroHandlerControl ≠ pushNonzeroHandlerControl := by
  simp [pushZeroHandlerControl, pushNonzeroHandlerControl,
    ObfuscationMath.Core.Abstraction.control, branchTag, currentHandler]

theorem handler_cfg_has_push_zero_to_jumpZero :
    graphHasEdge (recoveredGraph handlerBranchAbstraction)
      pushZeroHandlerControl jumpZeroHandlerControl := by
  apply (recovered_graph_exact handlerBranchAbstraction _ _).2
  exact ⟨InterpreterState.pushZero, InterpreterState.jumpZero, rfl, rfl, rfl⟩

theorem handler_cfg_has_push_nonzero_to_add :
    graphHasEdge (recoveredGraph handlerBranchAbstraction)
      pushNonzeroHandlerControl addHandlerControl := by
  apply (recovered_graph_exact handlerBranchAbstraction _ _).2
  exact ⟨InterpreterState.pushNonzero, InterpreterState.add, rfl, rfl, rfl⟩

theorem handler_cfg_has_jumpZero_to_halt :
    graphHasEdge (recoveredGraph handlerBranchAbstraction)
      jumpZeroHandlerControl handlerHaltControl := by
  apply (recovered_graph_exact handlerBranchAbstraction _ _).2
  exact ⟨InterpreterState.jumpZero, InterpreterState.halt, rfl, rfl, rfl⟩

theorem handler_cfg_has_add_to_halt :
    graphHasEdge (recoveredGraph handlerBranchAbstraction)
      addHandlerControl handlerHaltControl := by
  apply (recovered_graph_exact handlerBranchAbstraction _ _).2
  exact ⟨InterpreterState.add, InterpreterState.halt, rfl, rfl, rfl⟩

theorem handler_level_cfg_is_recoverable :
    handlerCfgRecoverable handlerBranchAbstraction := by
  exact
    finite_handler_control_faithful_abstraction_implies_handler_cfg_recoverable
      handlerBranchAbstraction

end ObfuscationMath.Applied.VM.HandlerLevelLTS
