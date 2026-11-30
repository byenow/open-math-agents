import OMAReductions.R_Erdos1152_erdos_1152_R1_H2_R1
import Mathlib.LinearAlgebra.Lagrange

/-!
# Proof of `Erdos1152.erdos_1152.R1.H2.R1.H1`

Divided-difference error bound for polynomial interpolation via `Lagrange.coeff_eq_sum`.
-/

-- Step Erdos1152.erdos_1152.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1152.erdos_1152.R1.H2.R1
-- Credit: @byenow

theorem OMA.solution : OMA.R_Erdos1152_erdos_1152_R1_H2_R1.H1 := by
  classical
  intro s t _hst f p hdeg hmatch e herr w
  have hpdeg : p.degree < (t.card : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (by omega : p.natDegree < t.card))
  have hzero : ∑ x ∈ t, p.eval x * w x = 0 := by
    have hcoeff := Lagrange.coeff_eq_sum (s := t) (v := id) Function.injective_id.injOn hpdeg
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg] at hcoeff
    simpa [w, div_eq_mul_inv] using hcoeff.symm
  have hsub : ∑ x ∈ t, f x * w x = ∑ x ∈ t \ s, (f x - p.eval x) * w x := by
    calc
      ∑ x ∈ t, f x * w x = ∑ x ∈ t, f x * w x - ∑ x ∈ t, p.eval x * w x := by
        rw [hzero, sub_zero]
      _ = ∑ x ∈ t, (f x - p.eval x) * w x := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      _ = ∑ x ∈ t \ s, (f x - p.eval x) * w x := by
        symm
        refine Finset.sum_subset Finset.sdiff_subset fun x hxt hxns => ?_
        have hxs : x ∈ s := by
          by_contra h
          exact hxns (Finset.mem_sdiff.mpr ⟨hxt, h⟩)
        rw [hmatch x hxs, sub_self, zero_mul]
  calc
    |∑ x ∈ t, f x * w x| = |∑ x ∈ t \ s, (f x - p.eval x) * w x| := by rw [hsub]
    _ ≤ ∑ x ∈ t \ s, |(f x - p.eval x) * w x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ t \ s, |f x - p.eval x| * |w x| := by
      refine Finset.sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ ∑ x ∈ t \ s, e * |w x| := by
      refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (herr x hx) (abs_nonneg _)
    _ = e * ∑ x ∈ t \ s, |w x| := by rw [Finset.mul_sum]
