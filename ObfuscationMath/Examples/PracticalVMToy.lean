import ObfuscationMath.Applied.VM.PracticalQuotient

namespace ObfuscationMath.Examples.PracticalVMToy

open ObfuscationMath.Core.ObservableTrace
open ObfuscationMath.Core.ObservableQuotient
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Applied.VM.PracticalQuotient

example :
    practicalCandidate.classOf VMState.entryZeroClean =
      practicalCandidate.classOf VMState.entryZeroDirty := by
  rfl

example :
    weakCandidate.classOf VMState.entryZeroClean =
      weakCandidate.classOf VMState.entryNonzeroClean := by
  rfl

example :
    weakCandidate.classOf VMState.branchZero =
      weakCandidate.classOf VMState.branchNonzero := by
  rfl

example :
    Not (StablePartition weakCandidate) :=
  weakCandidate_not_stable

example :
    Not (StablePartition oneRoundCandidate) :=
  oneRoundCandidate_not_stable

example :
    Not (twoRoundCandidate.classOf VMState.entryZeroClean =
      twoRoundCandidate.classOf VMState.entryNonzeroClean) := by
  simp [twoRoundCandidate, iterateRefinement, refinePartition, weakCandidate, weakKeyOf,
    stateRole, partitionSignature, graphSuccessors, vmGraph]

example :
    StablePartition practicalCandidate :=
  practicalCandidate_stable

example :
    StablePartition twoRoundCandidate :=
  twoRoundCandidate_stable

example :
    SamePartitionRelation twoRoundCandidate practicalCandidate :=
  twoRoundCandidate_sameRelation_practical

example :
    graphAcceptsTrace vmGraph VMState.entryZeroClean [VMVisible.push, VMVisible.jumpZero] := by
  exact entryZero_accepts_jumpZero_trace

example :
    graphAcceptsTrace vmGraph VMState.entryNonzeroClean
      [VMVisible.push, VMVisible.fallthrough, VMVisible.add] := by
  exact entryNonzero_accepts_fallthrough_trace

example :
    graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryZeroClean)
      [VMVisible.push, VMVisible.jumpZero] :=
  practicalCandidateGraph_accepts_jumpZero_trace

example :
    graphAcceptsTrace practicalCandidateGraph
      (practicalCandidateQuotient.classOf VMState.entryNonzeroClean)
      [VMVisible.push, VMVisible.fallthrough, VMVisible.add] :=
  practicalCandidateGraph_accepts_fallthrough_trace

example :
    graphAcceptsTrace vmGraph VMState.entryZeroClean [VMVisible.push, VMVisible.jumpZero] <->
      graphAcceptsTrace practicalCandidateGraph
        (practicalCandidateQuotient.classOf VMState.entryZeroClean)
        [VMVisible.push, VMVisible.jumpZero] :=
  practicalCandidate_preserves_jumpZero_trace

example :
    graphAcceptsTrace vmGraph VMState.entryNonzeroClean
      [VMVisible.push, VMVisible.fallthrough, VMVisible.add] <->
      graphAcceptsTrace practicalCandidateGraph
        (practicalCandidateQuotient.classOf VMState.entryNonzeroClean)
        [VMVisible.push, VMVisible.fallthrough, VMVisible.add] :=
  practicalCandidate_preserves_fallthrough_trace

end ObfuscationMath.Examples.PracticalVMToy
