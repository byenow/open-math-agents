import OMAReductions.R_Erdos456_erdos_456_parts_i_R1

/-!
# Proof of `Erdos456.erdos_456.parts.i.R1.H1`

Bridge lemma eliminating the `sInf` definitions `Erdos456.m` and `Erdos456.p` via Dirichlet's
theorem and complement counting to deduce density 1 of `{n | Erdos456.m n < Erdos456.p n}`.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_i_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h (M + 1) (Nat.succ_pos M)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let P : ℕ → Prop := fun n => Erdos456.m n < Erdos456.p n
  let Q : ℕ → Prop := fun n =>
    ∀ k : ℕ, 0 < k → n ∣ Nat.totient k → ∃ q ≤ k, q.Prime ∧ n ∣ (q - 1)
  have hsub : ((Finset.range N).filter fun n => ¬ P n) ⊆ (Finset.range N).filter Q := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨hn.1, fun k hk hdvd => ?_⟩
    rcases eq_or_ne n 0 with rfl | hne
    · exfalso
      have h0 : Nat.totient k = 0 := zero_dvd_iff.mp hdvd
      exact (Nat.totient_pos.mpr hk).ne' h0
    · have hne_set : {q | q.Prime ∧ q ≡ 1 [MOD n]}.Nonempty := by
        obtain ⟨q, _, hq, hmod⟩ :=
          Nat.forall_exists_prime_gt_and_modEq 0 hne (Nat.coprime_one_left n)
        exact ⟨q, hq, hmod⟩
      obtain ⟨hp, hmod⟩ := Nat.sInf_mem hne_set
      have hle_mk : Erdos456.m n ≤ k := Nat.sInf_le ⟨hk, hdvd⟩
      have hple : Erdos456.p n ≤ Erdos456.m n := not_lt.mp hn.2
      exact ⟨Erdos456.p n, le_trans hple hle_mk, hp, (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm⟩
  have hcount : Nat.count P N = ((Finset.range N).filter P).card :=
    Nat.count_eq_card_filter_range P N
  have hsum : ((Finset.range N).filter P).card +
      ((Finset.range N).filter fun n => ¬ P n).card = N := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hcard_le : ((Finset.range N).filter fun n => ¬ P n).card ≤
      ((Finset.range N).filter Q).card := Finset.card_le_card hsub
  have hbound_nat : (M + 1) * ((Finset.range N).filter fun n => ¬ P n).card ≤ N :=
    le_trans (Nat.mul_le_mul_left (M + 1) hcard_le) (hN₀ N (le_trans (le_max_left N₀ 1) hN))
  have hc_le : Nat.count P N ≤ N := by
    rw [hcount]
    omega
  have hdiff_nat : (M + 1) * (N - Nat.count P N) ≤ N := by
    have : N - Nat.count P N = ((Finset.range N).filter fun n => ¬ P n).card := by
      rw [hcount]
      omega
    rwa [this]
  have hdiff_real : ((M : ℝ) + 1) * ((N : ℝ) - (Nat.count P N : ℝ)) ≤ (N : ℝ) := by
    have hcast : (((M + 1) * (N - Nat.count P N) : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hdiff_nat
    push_cast [Nat.cast_sub hc_le] at hcast
    exact hcast
  rw [Real.dist_eq, abs_of_nonpos]
  · have hstep : 1 - (Nat.count P N : ℝ) / (N : ℝ) ≤ 1 / ((M : ℝ) + 1) := by
      rw [one_sub_div hNpos.ne', div_le_div_iff₀ hNpos hMpos]
      linarith
    linarith
  · rw [sub_nonpos, div_le_one hNpos]
    exact_mod_cast hc_le
