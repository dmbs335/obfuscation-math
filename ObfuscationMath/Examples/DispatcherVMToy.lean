import ObfuscationMath.Applied.VM.DispatcherPracticalQuotient

namespace ObfuscationMath.Examples.DispatcherVMToy

open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Applied.VM.DispatcherPracticalQuotient

example :
    practicalCandidate.classOf VMState.entryZeroClean =
      practicalCandidate.classOf VMState.entryZeroDirty := by
  rfl

example :
    weakCandidate.classOf VMState.entryZeroClean =
      weakCandidate.classOf VMState.entryNonzeroClean := by
  rfl

example :
    weakCandidate.classOf VMState.pushZeroHandler =
      weakCandidate.classOf VMState.pushNonzeroHandler := by
  rfl

example :
    Not (StablePartition weakCandidate) :=
  weakCandidate_not_stable

example :
    oneRoundCandidate.classOf VMState.entryZeroClean =
      oneRoundCandidate.classOf VMState.entryNonzeroClean :=
  oneRoundCandidate_entry_merge

example :
    Not (StablePartition oneRoundCandidate) :=
  oneRoundCandidate_not_stable

example :
    twoRoundCandidate.classOf VMState.entryZeroClean =
      twoRoundCandidate.classOf VMState.entryNonzeroClean :=
  twoRoundCandidate_entry_merge

example :
    Not (StablePartition twoRoundCandidate) :=
  twoRoundCandidate_not_stable

example :
    threeRoundCandidate.classOf VMState.entryZeroClean =
      threeRoundCandidate.classOf VMState.entryZeroDirty :=
  threeRoundCandidate_entryZero_noise_merge

example :
    threeRoundCandidate.classOf VMState.entryNonzeroClean =
      threeRoundCandidate.classOf VMState.entryNonzeroDirty :=
  threeRoundCandidate_entryNonzero_noise_merge

example :
    Not (threeRoundCandidate.classOf VMState.entryZeroClean =
      threeRoundCandidate.classOf VMState.entryNonzeroClean) :=
  threeRoundCandidate_entry_split

example :
    Not (threeRoundCandidate.classOf VMState.pushZeroHandler =
      threeRoundCandidate.classOf VMState.pushNonzeroHandler) :=
  threeRoundCandidate_push_split

example :
    Not (threeRoundCandidate.classOf VMState.branchZeroDispatch =
      threeRoundCandidate.classOf VMState.branchNonzeroDispatch) :=
  threeRoundCandidate_branch_split

example :
    StablePartition practicalCandidate :=
  practicalCandidate_stable

example :
    graphAcceptsTrace vmGraph VMState.entryZeroClean
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.jumpZero] := by
  exact entryZero_accepts_jump_trace

example :
    graphAcceptsTrace vmGraph VMState.entryNonzeroClean
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.add] := by
  exact entryNonzero_accepts_add_trace

example :
    graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryZeroClean)
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.jumpZero] :=
  practicalCandidateGraph_accepts_jump_trace

example :
    graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryNonzeroClean)
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.add] :=
  practicalCandidateGraph_accepts_add_trace

example :
    graphAcceptsTrace vmGraph VMState.entryZeroClean
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.jumpZero] <->
      graphAcceptsTrace practicalCandidateGraph
        (practicalCandidateQuotient.classOf VMState.entryZeroClean)
        [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.jumpZero] :=
  practicalCandidate_preserves_jump_trace

example :
    graphAcceptsTrace vmGraph VMState.entryNonzeroClean
      [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.add] <->
      graphAcceptsTrace practicalCandidateGraph
        (practicalCandidateQuotient.classOf VMState.entryNonzeroClean)
        [VMVisible.loadHandler, VMVisible.pushLit, VMVisible.dispatch, VMVisible.add] :=
  practicalCandidate_preserves_add_trace

end ObfuscationMath.Examples.DispatcherVMToy
