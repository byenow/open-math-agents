import OMAReductions.R_Erdos420_erdos_420_parts_iii_R1

-- Step Erdos420.erdos_420.parts.iii.R1.H1: hypothesis H1 of reduction Erdos420.erdos_420_parts_iii_R1
-- Credit: @byenow

/-!
Bridge implication for Erdős Problem 420 (part iii), reduction R1, hypothesis H1.
-/

open Filter
open scoped ArithmeticFunction.sigma

private lemma primeFactors_factorial_eq (m : ℕ) :
    m.factorial.primeFactors = (Finset.Icc 1 m).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc,
    Nat.factorial_ne_zero, ne_eq, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    exact ⟨⟨hp.one_le, (hp.dvd_factorial).mp hdvd⟩, hp⟩
  · rintro ⟨⟨_, hpm⟩, hp⟩
    exact ⟨hp, (hp.dvd_factorial).mpr hpm⟩

private lemma sigma_zero_factorial_eq (m : ℕ) :
    σ 0 m.factorial =
      ∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (m.factorial.factorization p + 1) := by
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors (Nat.factorial_ne_zero m),
    ← primeFactors_factorial_eq m]

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_iii_R1.H1 := by
  intro hH f hf_mono hf_le hf_tendsto
  let g : ℕ → ℕ := fun n => ⌊f n⌋₊
  have hg0 : g 0 = 0 := by
    apply Nat.floor_eq_zero.mpr
    have h0 : f 0 ≤ 0 := by
      simpa using hf_le 0
    linarith
  have hg_mono : Monotone g := fun m n hmn => Nat.floor_mono (hf_mono hmn)
  have hg_exp : ∀ n : ℕ, 1 ≤ n → Real.exp (g n : ℝ) ≤ (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgn_le_log : (g n : ℝ) ≤ Real.log n := by
      by_cases hfn : 0 ≤ f n
      · exact le_trans (Nat.floor_le hfn) (hf_le n)
      · have hg_zero : g n = 0 := Nat.floor_eq_zero.mpr (by linarith)
        rw [hg_zero, Nat.cast_zero]
        exact Real.log_nonneg hn_ge_one
    calc
      Real.exp (g n : ℝ) ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hgn_le_log
      _ = (n : ℝ) := Real.exp_log hn_pos
  have hg_tendsto : ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ g n := by
    intro M
    rcases (tendsto_atTop.mp hf_tendsto (M : ℝ)).exists_forall_of_atTop with ⟨N, hN⟩
    exact ⟨N, fun n hn => Nat.le_floor (hN n hn)⟩
  intro x hx
  have hx1 : (1 : ℝ) < x := hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq_gt⟩ := exists_nat_gt (1 / ε)
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := lt_trans (div_pos one_pos hε) hq_gt
  have hq_pos : 0 < q := by exact_mod_cast hq_pos_real
  have hεq : (1 : ℝ) < ε * (q : ℝ) := by
    rwa [div_lt_iff₀ hε, mul_comm] at hq_gt
  let a : ℕ := ⌊(q : ℝ) * x⌋₊
  have hqa : q ≤ a := by
    apply Nat.le_floor
    nlinarith
  have hac : a * q < (a + 1) * q := by
    nlinarith
  obtain ⟨n, h_lo, h_hi⟩ := hH g hg0 hg_mono hg_exp hg_tendsto a q (a + 1) q hq_pos hq_pos hqa hac
  rw [← sigma_zero_factorial_eq n, ← sigma_zero_factorial_eq (n + g n)] at h_lo h_hi
  refine ⟨Erdos420.F f n, ⟨n, rfl⟩, ?_⟩
  have h_sig_pos : (0 : ℝ) < (σ 0 n.factorial : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 0 _ (Nat.factorial_ne_zero n)
  have h_lo_real : (a : ℝ) * (σ 0 n.factorial : ℝ) < (q : ℝ) * (σ 0 (n + g n).factorial : ℝ) := by
    exact_mod_cast h_lo
  have h_hi_real : (q : ℝ) * (σ 0 (n + g n).factorial : ℝ) <
      ((a + 1 : ℕ) : ℝ) * (σ 0 n.factorial : ℝ) := by
    exact_mod_cast h_hi
  have hF_lo : (a : ℝ) / (q : ℝ) < Erdos420.F f n := by
    rw [Erdos420.F, div_lt_div_iff₀ hq_pos_real h_sig_pos]
    linarith
  have hF_hi : Erdos420.F f n < ((a : ℝ) + 1) / (q : ℝ) := by
    rw [Erdos420.F, div_lt_div_iff₀ h_sig_pos hq_pos_real]
    push_cast at h_hi_real
    linarith
  have ha_le : (a : ℝ) ≤ (q : ℝ) * x := Nat.floor_le (by positivity)
  have ha_gt : (q : ℝ) * x < (a : ℝ) + 1 := Nat.lt_floor_add_one ((q : ℝ) * x)
  have hx_lo : x - ε < (a : ℝ) / (q : ℝ) := by
    rw [lt_div_iff₀ hq_pos_real]
    nlinarith
  have hx_hi : ((a : ℝ) + 1) / (q : ℝ) < x + ε := by
    rw [div_lt_iff₀ hq_pos_real]
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
