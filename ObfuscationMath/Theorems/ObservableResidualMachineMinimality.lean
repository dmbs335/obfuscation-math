import ObfuscationMath.Theorems.ObservableResidualMachineUniversal

namespace ObfuscationMath.Theorems.ObservableResidualMachineMinimality

open ObfuscationMath.Core.Trace
open ObfuscationMath.Core.Observation
open ObfuscationMath.Core.ObservableMinimization
open ObfuscationMath.Theorems.ObservableQuotientIsomorphism
open ObfuscationMath.Theorems.ObservableResidualTraceQuotient
open ObfuscationMath.Theorems.ObservableResidualMachine
open ObfuscationMath.Theorems.ObservableResidualMachineUniversal

private def dedupList
    {alpha : Type}
    [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | a :: rest =>
      let dedupRest := dedupList rest
      if a ∈ dedupRest then dedupRest else a :: dedupRest

private theorem mem_dedupList
    {alpha : Type}
    [DecidableEq alpha]
    (x : alpha) :
    forall xs : List alpha, x ∈ dedupList xs <-> x ∈ xs
  | [] => by simp [dedupList]
  | a :: rest => by
      by_cases h : a ∈ dedupList rest
      · constructor
        · intro hx
          have hxRest : x ∈ dedupList rest := by
            simpa [dedupList, h] using hx
          have hxRest' : x ∈ rest := (mem_dedupList x rest).1 hxRest
          exact List.mem_cons_of_mem a hxRest'
        · intro hx
          have hxRest : x ∈ rest := by
            rcases List.mem_cons.1 hx with rfl | hxRest
            · exact (mem_dedupList x rest).1 (by simpa using h)
            · exact hxRest
          have hxDedup : x ∈ dedupList rest := (mem_dedupList x rest).2 hxRest
          simpa [dedupList, h] using hxDedup
      · simp [dedupList, h, mem_dedupList x rest]

private theorem nodup_dedupList
    {alpha : Type}
    [DecidableEq alpha] :
    forall xs : List alpha, List.Nodup (dedupList xs)
  | [] => by simp [dedupList]
  | a :: rest => by
      by_cases h : a ∈ dedupList rest
      · simpa [dedupList, h] using nodup_dedupList rest
      · simp [dedupList, h, nodup_dedupList rest]

def rawRealizedClassEnumeration
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg) :
    List (RealizedClass p) :=
  (partitionClasses p).attach

instance realizedClassDecidableEq
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    [DecidableEq p.Class] :
    DecidableEq (RealizedClass p) := by
  unfold RealizedClass
  infer_instance

instance residualTraceMachineOfStablePartitionStateDecidableEq
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    [DecidableEq p.Class]
    (hstable : StablePartition p) :
    DecidableEq (residualTraceMachineOfStablePartition hstable).State := by
  dsimp [residualTraceMachineOfStablePartition]
  infer_instance

theorem mem_rawRealizedClassEnumeration
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    (cls : RealizedClass p) :
    cls ∈ rawRealizedClassEnumeration p := by
  exact List.mem_attach (partitionClasses p) cls

def realizedClassEnumeration
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class] :
    List (RealizedClass p) :=
  dedupList (rawRealizedClassEnumeration p)

theorem mem_realizedClassEnumeration
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    [DecidableEq p.Class]
    (cls : RealizedClass p) :
    cls ∈ realizedClassEnumeration p := by
  exact (mem_dedupList cls (rawRealizedClassEnumeration p)).2
    (mem_rawRealizedClassEnumeration cls)

theorem realizedClassEnumeration_nodup
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    [DecidableEq p.Class] :
    List.Nodup (realizedClassEnumeration p) :=
  nodup_dedupList (rawRealizedClassEnumeration p)

def realizedClassCount
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (p : ObservablePartition fg)
    [DecidableEq p.Class] : Nat :=
  (realizedClassEnumeration p).length

def stableResidualMachineStateCount
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    [DecidableEq p.Class]
    (_hstable : StablePartition p) : Nat :=
  realizedClassCount p

noncomputable def choosePreimage
    {vis : Type}
    {m1 m2 : ResidualTraceMachine vis}
    (h : ResidualTraceMachineHomomorphism m1 m2) :
    m2.State -> m1.State :=
  fun dst => Classical.choose (h.surjective dst)

theorem choosePreimage_exact
    {vis : Type}
    {m1 m2 : ResidualTraceMachine vis}
    (h : ResidualTraceMachineHomomorphism m1 m2)
    (dst : m2.State) :
    h.toFun (choosePreimage h dst) = dst :=
  Classical.choose_spec (h.surjective dst)

theorem choosePreimage_injective
    {vis : Type}
    {m1 m2 : ResidualTraceMachine vis}
    (h : ResidualTraceMachineHomomorphism m1 m2) :
    ∀ ⦃dst1 dst2 : m2.State⦄,
      choosePreimage h dst1 = choosePreimage h dst2 -> dst1 = dst2 := by
  intro dst1 dst2 hEq
  calc
    dst1 = h.toFun (choosePreimage h dst1) := by
      symm
      exact choosePreimage_exact h dst1
    _ = h.toFun (choosePreimage h dst2) := congrArg h.toFun hEq
    _ = dst2 := choosePreimage_exact h dst2

private theorem length_le_of_nodup_subset
    {alpha : Type}
    [DecidableEq alpha]
    {left right : List alpha}
    (hleft : List.Nodup left)
    (hright : List.Nodup right)
    (hsubset : left ⊆ right) :
    left.length <= right.length := by
  induction left generalizing right with
  | nil =>
      simp
  | cons a tail ih =>
      rcases List.nodup_cons.1 hleft with ⟨haTail, htail⟩
      have haRight : a ∈ right := hsubset (by simp)
      have htailSubset : tail ⊆ right.erase a := by
        intro x hx
        have hxRight : x ∈ right := hsubset (by simp [hx])
        have hxNe : x ≠ a := by
          intro hEq
          subst hEq
          exact haTail hx
        exact (List.Nodup.mem_erase_iff hright).2 ⟨hxNe, hxRight⟩
      have hrightErase : List.Nodup (right.erase a) :=
        List.Nodup.erase a hright
      have htailLen : tail.length <= (right.erase a).length :=
        ih htail hrightErase htailSubset
      calc
        (a :: tail).length = tail.length + 1 := by simp
        _ <= (right.erase a).length + 1 := Nat.succ_le_succ htailLen
        _ = right.length := by
          rw [List.length_erase_of_mem haRight]
          exact Nat.sub_add_cancel (Nat.succ_le_of_lt (List.length_pos_of_mem haRight))

theorem residualTraceMachineHomomorphism_stateCount_le
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p q : ObservablePartition fg}
    (hp : StablePartition p)
    (hq : StablePartition q)
    [DecidableEq p.Class]
    [DecidableEq q.Class]
    (hhom : ResidualTraceMachineHomomorphism
      (residualTraceMachineOfStablePartition hq)
      (residualTraceMachineOfStablePartition hp)) :
    stableResidualMachineStateCount hp <=
      stableResidualMachineStateCount hq := by
  let preimage := choosePreimage hhom
  have hpreimageInj :
      ∀ ⦃dst1 dst2 : RealizedClass p⦄,
        preimage dst1 = preimage dst2 -> dst1 = dst2 :=
    choosePreimage_injective hhom
  have hmapNodup :
      List.Nodup ((realizedClassEnumeration p).map preimage) := by
    have hpair :
        List.Pairwise (fun a b : RealizedClass p => a ≠ b)
          (realizedClassEnumeration p) := by
      simpa [List.Nodup] using realizedClassEnumeration_nodup (p := p)
    have hpairMap :
        List.Pairwise (fun a b : RealizedClass q => a ≠ b)
          ((realizedClassEnumeration p).map preimage) :=
      hpair.map preimage (fun a b hab => by
        intro hEq
        exact hab (hpreimageInj hEq))
    simpa [List.Nodup] using hpairMap
  have hmapSubset :
      ((realizedClassEnumeration p).map preimage) ⊆ realizedClassEnumeration q := by
    intro cls hcls
    rcases List.mem_map.1 hcls with ⟨src, _, rfl⟩
    exact mem_realizedClassEnumeration (p := q) (preimage src)
  have hlen :
      ((realizedClassEnumeration p).map preimage).length <=
        (realizedClassEnumeration q).length :=
    length_le_of_nodup_subset hmapNodup (realizedClassEnumeration_nodup (p := q)) hmapSubset
  simpa [stableResidualMachineStateCount, realizedClassCount] using hlen

theorem coarsestStableResidualMachine_stateCount_minimal
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    {p : ObservablePartition fg}
    [DecidableEq p.Class]
    (hp : CoarsestStablePartition p)
    {q : ObservablePartition fg}
    [DecidableEq q.Class]
    (hq : StablePartition q) :
    stableResidualMachineStateCount hp.1 <=
      stableResidualMachineStateCount hq := by
  let _ : DecidableEq (residualTraceMachineOfStablePartition hp.1).State := inferInstance
  let _ : DecidableEq (residualTraceMachineOfStablePartition hq).State := inferInstance
  exact residualTraceMachineHomomorphism_stateCount_le
    hp.1
    hq
    (refinementInducesResidualTraceMachineHomomorphism hp.1 hq (hp.2 q hq))

theorem canonicalResidualTraceMachine_stateCount_minimal
    {alpha vis : Type}
    [DecidableEq alpha]
    [DecidableEq vis]
    {fg : FiniteObservableGraph alpha vis}
    (w : ResidualTraceQuotientUniversalWitness fg)
    {q : ObservablePartition fg}
    [DecidableEq q.Class]
    (hq : StablePartition q) :
    let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
    let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
    stableResidualMachineStateCount w.terminal.stable <=
      stableResidualMachineStateCount hq := by
  let _ : DecidableEq w.partition.Class := Classical.typeDecidableEq w.partition.Class
  let _ : DecidableEq q.Class := Classical.typeDecidableEq q.Class
  let _ : DecidableEq (residualTraceMachineOfStablePartition w.terminal.stable).State := inferInstance
  let _ : DecidableEq (residualTraceMachineOfStablePartition hq).State := inferInstance
  simpa [canonicalResidualTraceMachine] using
    (residualTraceMachineHomomorphism_stateCount_le
      w.terminal.stable
      hq
      (canonicalResidualTraceMachineFactor w hq))

end ObfuscationMath.Theorems.ObservableResidualMachineMinimality
