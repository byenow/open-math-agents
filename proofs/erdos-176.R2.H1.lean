import OMAReductions.R_erdos_176_R2

theorem OMA.solution : OMA.R_erdos_176_R2.H1 := by
  intro h c _hc0 hc1
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - c))
  have hm1 : 1 < (m : ℝ) * (1 - c) := (div_lt_iff₀ (sub_pos.mpr hc1)).mp hm
  have hmc : c * ((m : ℝ) + 2) ≤ (m : ℝ) + 1 := by nlinarith
  obtain ⟨C, hC, hCspec⟩ := h m
  refine ⟨(C : ℝ), by exact_mod_cast hC, fun k hk N hN f hf => ?_⟩
  have hN' : C ^ k ≤ N := by exact_mod_cast hN
  obtain ⟨a, d, ha, hd, had, hineq⟩ := hCspec k hk N hN' f hf
  refine ⟨a, d, ha, hd, had, ?_⟩
  have hineqR : ((m : ℝ) + 1) * (k : ℝ) ≤
      ((m : ℝ) + 2) * |((∑ i ∈ Finset.range k, f (a + i * d) : ℤ) : ℝ)| := by
    exact_mod_cast hineq
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  nlinarith
