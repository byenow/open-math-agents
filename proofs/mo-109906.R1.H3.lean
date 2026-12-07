import OMAReductions.R_mo_109906_R1

-- Step mo-109906.R1.H3: hypothesis H3 of reduction mo-109906.R1
-- Credit: @byenow

open Finset Polynomial Real OMA.S_mo_109906

private lemma L_coeff (n k : ℕ) :
    (L n).coeff k = (-1 : ℝ) ^ k * ((n + 1).choose (k + 1) : ℝ) / (k.factorial : ℝ) := by
  rw [L, finsetSum_coeff]
  by_cases hk : k ∈ range (n + 1)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [coeff_monomial, hbk]
    · intro h
      exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · have hlt : n + 1 < k + 1 := by
        simp only [mem_range, not_lt] at hk
        omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    · intro b hb
      have hbk : b ≠ k := by
        intro h
        subst h
        exact hk hb
      simp [coeff_monomial, hbk]

private lemma coeff_X_mul_derivative (p : ℝ[X]) (k : ℕ) :
    (X * p.derivative).coeff k = (k : ℝ) * p.coeff k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

private lemma coeff_X_mul_derivative_derivative (p : ℝ[X]) (k : ℕ) :
    (X * p.derivative.derivative).coeff k = (k : ℝ) * ((k : ℝ) + 1) * p.coeff (k + 1) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_derivative, coeff_derivative]
    push_cast
    ring

private lemma L_ode (n : ℕ) :
    X * (L n).derivative.derivative + (C (2 : ℝ) - X) * (L n).derivative + C (n : ℝ) * L n = 0 := by
  ext k
  rw [coeff_zero, coeff_add, coeff_add, sub_mul, coeff_sub, coeff_C_mul, coeff_C_mul,
    coeff_X_mul_derivative_derivative, coeff_X_mul_derivative, coeff_derivative, L_coeff, L_coeff]
  by_cases hkn : k ≤ n
  · have hchoose_nat :
        (n + 1).choose (k + 2) * (k + 2) = (n + 1).choose (k + 1) * (n - k) := by
      have h := Nat.choose_succ_right_eq (n + 1) (k + 1)
      simpa [Nat.add_sub_add_right] using h
    have hchoose :
        ((n + 1).choose (k + 2) : ℝ) * ((k : ℝ) + 2) =
          ((n + 1).choose (k + 1) : ℝ) * ((n : ℝ) - (k : ℝ)) := by
      have hcast := congrArg (fun m : ℕ => (m : ℝ)) hchoose_nat
      push_cast [Nat.cast_sub hkn] at hcast
      linarith
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac, pow_succ]
    field_simp [hfac_ne, hk1_ne]
    linear_combination -((-1 : ℝ) ^ k * hchoose)
  · have hlt1 : n + 1 < k + 1 := by omega
    have hlt2 : n + 1 < k + 2 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

private lemma L_ode_eval (n : ℕ) (x : ℝ) :
    x * (L n).derivative.derivative.eval x + (2 - x) * (L n).derivative.eval x +
      (n : ℝ) * (L n).eval x = 0 := by
  have h := congrArg (fun p : ℝ[X] => p.eval x) (L_ode n)
  simpa [eval_add, eval_mul, eval_sub, eval_C, eval_X] using h

private lemma hasDerivAt_sonin (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt
      (fun t => ((L n).derivative.eval t) ^ 2 + (n : ℝ) / t * ((L n).eval t) ^ 2)
      (2 * (x - 2) / x * ((L n).derivative.eval x) ^ 2 -
        (n : ℝ) / x ^ 2 * ((L n).eval x) ^ 2) x := by
  have hL : HasDerivAt (fun t => (L n).eval t) ((L n).derivative.eval x) x :=
    (L n).hasDerivAt x
  have hL' : HasDerivAt (fun t => (L n).derivative.eval t)
      ((L n).derivative.derivative.eval x) x :=
    (L n).derivative.hasDerivAt x
  have hL_sq : HasDerivAt (fun t => ((L n).eval t) ^ 2)
      (2 * ((L n).eval x) ^ 1 * (L n).derivative.eval x) x := hL.pow 2
  have hL'_sq : HasDerivAt (fun t => ((L n).derivative.eval t) ^ 2)
      (2 * ((L n).derivative.eval x) ^ 1 * (L n).derivative.derivative.eval x) x := hL'.pow 2
  have hinv : HasDerivAt (fun t => (n : ℝ) / t) (-(n : ℝ) / x ^ 2) x := by
    have h := (hasDerivAt_inv hx).const_mul (n : ℝ)
    simpa [div_eq_mul_inv, mul_neg] using h
  have hsum : HasDerivAt
      (fun t => ((L n).derivative.eval t) ^ 2 + (n : ℝ) / t * ((L n).eval t) ^ 2)
      (2 * ((L n).derivative.eval x) ^ 1 * (L n).derivative.derivative.eval x +
        (-(n : ℝ) / x ^ 2 * ((L n).eval x) ^ 2 +
          (n : ℝ) / x * (2 * ((L n).eval x) ^ 1 * (L n).derivative.eval x))) x :=
    hL'_sq.add (hinv.mul hL_sq)
  refine hsum.congr_deriv ?_
  have hode := L_ode_eval n x
  field_simp [hx]
  linear_combination 2 * x * (L n).derivative.eval x * hode

theorem OMA.solution : OMA.R_mo_109906_R1.H3 := by
  intro n _ a c ha hac hc hLa hLc
  let E : ℝ → ℝ := fun t => ((L n).derivative.eval t) ^ 2 + (n : ℝ) / t * ((L n).eval t) ^ 2
  have hE_deriv : ∀ x ∈ Set.Icc a c,
      HasDerivAt E
        (2 * (x - 2) / x * ((L n).derivative.eval x) ^ 2 -
          (n : ℝ) / x ^ 2 * ((L n).eval x) ^ 2) x := by
    intro x hx
    exact hasDerivAt_sonin n (ne_of_gt (lt_of_lt_of_le ha hx.1))
  have hE_cont : ContinuousOn E (Set.Icc a c) := fun x hx =>
    (hE_deriv x hx).continuousAt.continuousWithinAt
  have hE_diff : DifferentiableOn ℝ E (interior (Set.Icc a c)) := fun x hx =>
    (hE_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hE_nonpos : ∀ x ∈ interior (Set.Icc a c), deriv E x ≤ 0 := by
    intro x hx
    have hxIcc : x ∈ Set.Icc a c := interior_subset hx
    rw [(hE_deriv x hxIcc).deriv]
    have hx_pos : 0 < x := lt_of_lt_of_le ha hxIcc.1
    have hx_le2 : x ≤ 2 := le_trans hxIcc.2 hc
    have h1 : 2 * (x - 2) / x * ((L n).derivative.eval x) ^ 2 ≤ 0 := by
      have hfrac : 2 * (x - 2) / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hx_pos.le
      exact mul_nonpos_of_nonpos_of_nonneg hfrac (sq_nonneg _)
    have h2 : 0 ≤ (n : ℝ) / x ^ 2 * ((L n).eval x) ^ 2 := by positivity
    linarith
  have hanti : AntitoneOn E (Set.Icc a c) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a c) hE_cont hE_diff hE_nonpos
  have hEc_le_Ea : E c ≤ E a :=
    hanti (Set.left_mem_Icc.mpr hac) (Set.right_mem_Icc.mpr hac) hac
  have hsq : ((L n).derivative.eval c) ^ 2 ≤ ((L n).derivative.eval a) ^ 2 := by
    simpa [E, hLa, hLc] using hEc_le_Ea
  exact sq_le_sq.mp hsq
