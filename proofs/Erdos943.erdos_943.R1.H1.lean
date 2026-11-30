import OMAReductions.R_Erdos943_erdos_943_R1

/-!
Proof of `OMA.R_Erdos943_erdos_943_R1.H1`.
-/

open AdditiveCombinatorics Nat Filter
open scoped Classical

private lemma powerful_iff (x : ℕ) :
    Powerful x ↔ ∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x := by
  constructor
  · intro hx p hp hpx
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact hx p (Nat.mem_primeFactors.mpr ⟨hp, hpx, hx0⟩)
  · intro hx p hp
    have h := Nat.mem_primeFactors.mp hp
    exact hx p h.1 h.2.1

private lemma sumRep_powerful_le (n : ℕ) :
    sumRep Powerful n ≤
      ((Finset.range (n + 1)).filter fun x =>
        (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
        (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x))).card := by
  refine le_trans (le_of_eq (sumRep_def (Set.ofPred Powerful) n)) ?_
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp ⊢
    have hsum : p.1 + p.2 = n := by simpa using hp.1
    refine ⟨by omega, (powerful_iff p.1).mp hp.2.1, ?_⟩
    have hp2 : n - p.1 = p.2 := by omega
    rw [hp2]
    exact (powerful_iff p.2).mp hp.2.2
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
    have hp_sum : p.1 + p.2 = n := by simpa using hp.1
    have hq_sum : q.1 + q.2 = n := by simpa using hq.1
    exact Prod.ext hpq (by omega)

theorem OMA.solution : OMA.R_Erdos943_erdos_943_R1.H1 := by
  intro h
  let o : ℕ → ℝ := fun n => Real.log (max 1 (sumRep Powerful n : ℝ)) / Real.log (n : ℝ)
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
    obtain ⟨N, hN⟩ := h (k + 1) (Nat.succ_pos k)
    refine Filter.eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    set m : ℝ := max 1 (sumRep Powerful n : ℝ)
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
    have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
    have hpow : m ^ (k + 1) ≤ (n : ℝ) := by
      dsimp only [m]
      rcases max_cases (1 : ℝ) (sumRep Powerful n : ℝ) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, one_pow]
        exact le_of_lt hn1
      · rw [hm]
        have hle : (sumRep Powerful n) ^ (k + 1) ≤ n :=
          le_trans (Nat.pow_le_pow_left (sumRep_powerful_le n) (k + 1)) (hN n hnN)
        exact_mod_cast hle
    have hlog_le : ((k : ℝ) + 1) * Real.log m ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (pow_pos hm_pos (k + 1)) hpow
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    have ho_nonneg : 0 ≤ o n := div_nonneg hlogm (le_of_lt hlogn)
    have hnorm : ‖o n‖ = o n := Real.norm_of_nonneg ho_nonneg
    have h1norm : c * ‖(1 : ℕ → ℝ) n‖ = c := by simp
    rw [hnorm, h1norm]
    have ho_le : o n ≤ 1 / ((k : ℝ) + 1) := by
      change Real.log m / Real.log (n : ℝ) ≤ 1 / ((k : ℝ) + 1)
      rw [div_le_div_iff₀ hlogn (by positivity)]
      linarith
    exact le_trans ho_le (le_of_lt hk)
  · refine Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hpos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
    have hm_pos : 0 < max (1 : ℝ) (sumRep Powerful n : ℝ) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [Real.rpow_def_of_pos hpos]
    dsimp only [o]
    rw [mul_div_cancel₀ _ (ne_of_gt hlogn), Real.exp_log hm_pos]
    exact le_max_right _ _
