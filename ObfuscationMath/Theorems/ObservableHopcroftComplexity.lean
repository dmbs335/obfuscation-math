import ObfuscationMath.Core.ObservableHopcroftMinimization

namespace ObfuscationMath.Theorems.ObservableHopcroftComplexity

open ObfuscationMath.Core.ObservableHopcroftMinimization

theorem log2_monotone
    {a b : Nat}
    (hab : a ≤ b) :
    a.log2 ≤ b.log2 := by
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    simp [ha]
  · by_cases ha : a = 0
    · simp [ha]
    · exact
        (Nat.le_log2 hb).2
          (Nat.le_trans (Nat.log2_self_le ha) hab)

theorem smaller_half_charge_budget_step
    {n m : Nat}
    (hm : 0 < m)
    (hhalf : m ≤ n / 2) :
    m.log2 + 1 ≤ n.log2 := by
  have hmul : m * 2 ≤ n := (Nat.le_div_iff_mul_le (by decide)).1 hhalf
  have hnzero : n ≠ 0 := by
    have hposMul : 0 < m * 2 := Nat.mul_pos hm (by decide)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hposMul hmul)
  exact
    (Nat.le_log2 hnzero).2
      (by
        calc
          2 ^ (m.log2 + 1) = 2 ^ m.log2 * 2 := by
            rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ m * 2 := Nat.mul_le_mul_right 2 (Nat.log2_self_le (Nat.ne_of_gt hm))
          _ ≤ n := hmul)

theorem smaller_half_trace_length_le_log_budget
    {n : Nat}
    {trace : List Nat}
    (htrace : SmallerHalfChargeTrace n trace) :
    trace.length ≤ n.log2 + 1 := by
  induction htrace with
  | singleton hpos =>
      simpa using Nat.succ_le_succ (Nat.zero_le n.log2)
  | @step n m tail hpos hm hhalf htail ih =>
      have hbudget : m.log2 + 1 ≤ n.log2 :=
        smaller_half_charge_budget_step hm hhalf
      calc
        (n :: tail).length = tail.length + 1 := by simp
        _ ≤ (m.log2 + 1) + 1 := Nat.succ_le_succ ih
        _ ≤ n.log2 + 1 := Nat.add_le_add_right hbudget 1

theorem smaller_half_trace_length_le_global_budget
    {stateCount start : Nat}
    {trace : List Nat}
    (htrace : SmallerHalfChargeTrace start trace)
    (hstart : start ≤ stateCount) :
    trace.length ≤ stateCount.log2 + 1 := by
  have hlocal : trace.length ≤ start.log2 + 1 :=
    smaller_half_trace_length_le_log_budget htrace
  have hmono : start.log2 ≤ stateCount.log2 :=
    log2_monotone hstart
  have hbudget : start.log2 + 1 ≤ stateCount.log2 + 1 :=
    Nat.add_le_add_right hmono 1
  exact Nat.le_trans hlocal hbudget

theorem total_charge_cost_le_length_mul_bound
    {traces : List (List Nat)}
    {bound : Nat}
    (hbound :
      forall trace,
        List.Mem trace traces ->
          chargeTraceCost trace ≤ bound) :
    totalChargeCost traces ≤ traces.length * bound := by
  induction traces with
  | nil =>
      simp [totalChargeCost]
  | cons trace rest ih =>
      have htrace : chargeTraceCost trace ≤ bound :=
        hbound trace (List.mem_cons_self _ _)
      have hrest :
          forall t,
            List.Mem t rest ->
              chargeTraceCost t ≤ bound := by
        intro t ht
        exact hbound t (List.mem_cons_of_mem _ ht)
      calc
        totalChargeCost (trace :: rest)
          = chargeTraceCost trace + totalChargeCost rest := by
              rfl
        _ ≤ bound + rest.length * bound := by
              exact Nat.add_le_add htrace (ih hrest)
        _ = (trace :: rest).length * bound := by
              simp [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem hopcroft_trace_cost_le_budget
    (w : HopcroftWorklistWitness)
    {trace : List Nat}
    (hmem : List.Mem trace w.edgeChargeTraces) :
    chargeTraceCost trace ≤ hopcroftChargeBudget w := by
  rcases w.trace_bounded trace hmem with ⟨start, htrace, hstart⟩
  unfold hopcroftChargeBudget
  exact smaller_half_trace_length_le_global_budget htrace hstart

theorem hopcroft_total_charge_cost_le_edgeCount_mul_log_stateCount
    (w : HopcroftWorklistWitness) :
    totalChargeCost w.edgeChargeTraces ≤
      w.edgeChargeTraces.length * hopcroftChargeBudget w := by
  apply total_charge_cost_le_length_mul_bound
  intro trace hmem
  exact hopcroft_trace_cost_le_budget w hmem

end ObfuscationMath.Theorems.ObservableHopcroftComplexity
