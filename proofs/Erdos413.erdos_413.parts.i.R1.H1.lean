import OMAReductions.R_Erdos413_erdos_413_parts_i_R1

/-!
Proof of `OMA.R_Erdos413_erdos_413_parts_i_R1.H1`.
-/

theorem OMA.solution : OMA.R_Erdos413_erdos_413_parts_i_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hnN, hnd⟩ := h (N + 1)
  refine ⟨n, ?_, by omega⟩
  intro m hm
  have hcard : m.primeFactors.card ≤ n - m := by
    by_cases hd : n - m ≤ Nat.log 2 n
    · simpa [Nat.sub_sub_self hm.le] using hnd (n - m) (by omega) hd
    · rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have h1 : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        have h2 : ∏ p ∈ m.primeFactors, p ≤ m :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.prod_primeFactors_dvd m)
        have h3 : n < 2 ^ (n - m) :=
          (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).trans_le
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h4 : 2 ^ m.primeFactors.card < 2 ^ (n - m) := by omega
        exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h4).le
  have hle : m + ArithmeticFunction.cardDistinctFactors m ≤ n := by
    have hfin : m.primeFactorsList.toFinset = m.primeFactors := by
      ext p
      rcases eq_or_ne m 0 with rfl | hm0 <;> simp [Nat.mem_primeFactors, *]
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, hfin]
    omega
  dsimp only
  exact_mod_cast hle
