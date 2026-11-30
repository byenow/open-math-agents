import OMAReductions.R_erdos_870_R1

-- Step erdos-870.R1.H1: hypothesis H1 of reduction erdos-870.R1
-- Credit: @byenow
-- H1 := (∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, ∀ A : Set ℕ, OMA.S_erdos_870.IsBasisOfOrder A k →       (∀ᶠ n : ℕ in Filter.atTop, Real.log n ≤ ((m : ℝ) + 1) * OMA.S_erdos_870.r A k n) →         ∃ B ⊆ A, OMA.S_erdos_870.IsMinimalBasisOfOrder B k) →     ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, OMA.S_erdos_870.IsBasisOfOrder A k →       (∀ᶠ n : ℕ in Filter.atTop, c * Real.log n ≤ OMA.S_erdos_870.r A k n) →         ∃ B ⊆ A, OMA.S_erdos_870.IsMinimalBasisOfOrder B k

theorem OMA.solution : OMA.R_erdos_870_R1.H1 := by
  intro h k hk
  obtain ⟨m, hm⟩ := h k hk
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨1 / ((m : ℝ) + 1), by positivity, fun A hA hr => hm A hA ?_⟩
  refine hr.mono fun n hn => ?_
  have hmul := mul_le_mul_of_nonneg_left hn hm_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hmul

