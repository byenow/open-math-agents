import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R1
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.AdjoinRoot

/-!
# Quadratic Artin factorization of elliptic curve L-functions (formal Dirichlet series)

This file proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R1.H1`:
for a quadratic extension `F / K` of number fields `F = K(t)` with `t^2 = d` (`¬ IsSquare d`),
an elliptic curve `A : y^2 = x^3 + ax + b` over `K`, and its quadratic twist
`D : y^2 = x^3 + d^2 a x + d^3 b`, there exist finitely supported integer arithmetic functions
`U, V` with nonzero rational value at `1` such that
`U * (A⁄F).LFunction = V * (A.LFunction * D.LFunction)`.
-/

open scoped WeierstrassCurve.Affine BigOperators Classical
open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open Polynomial

namespace ArtinQuadFactorization

/-! ### Section 1: Finite-field elliptic curve point counting for quadratic twists -/

private abbrev shortAff {R : Type*} [Zero R] (a b : R) : WeierstrassCurve.Affine R :=
  WeierstrassCurve.toAffine ⟨0, 0, 0, a, b⟩

section FiniteFieldCount

variable {κ : Type*} [Field κ] [Fintype κ] [DecidableEq κ]

private lemma isSquare_mul_of_not_isSquare (h2 : (2 : κ) ≠ 0) {x y : κ}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) :
    IsSquare (x * y) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := κˣ)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx0))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 y hy0))
  have hm_odd : ¬ Even m := by
    rintro ⟨k, rfl⟩
    apply hx
    refine ⟨(g ^ k : κˣ), ?_⟩
    have h1 : ((g ^ k : κˣ) : κ) * ((g ^ k : κˣ) : κ) = ((g ^ (k + k) : κˣ) : κ) := by
      rw [← Units.val_mul, ← zpow_add]
    rw [h1, hm]
    rfl
  have hn_odd : ¬ Even n := by
    rintro ⟨k, rfl⟩
    apply hy
    refine ⟨(g ^ k : κˣ), ?_⟩
    have h1 : ((g ^ k : κˣ) : κ) * ((g ^ k : κˣ) : κ) = ((g ^ (k + k) : κˣ) : κ) := by
      rw [← Units.val_mul, ← zpow_add]
    rw [h1, hn]
    rfl
  have hmn : Even (m + n) := by
    rw [Int.even_add]
    exact iff_of_false hm_odd hn_odd
  obtain ⟨k, hk⟩ := hmn
  refine ⟨(g ^ k : κˣ), ?_⟩
  have h1 : ((g ^ k : κˣ) : κ) * ((g ^ k : κˣ) : κ) = ((g ^ (m + n) : κˣ) : κ) := by
    rw [← Units.val_mul, ← zpow_add, ← hk]
  rw [h1, zpow_add, Units.val_mul, hm, hn]
  rfl

private lemma card_sq_eq (h2 : (2 : κ) ≠ 0) (c : κ) :
    Fintype.card {y : κ // y ^ 2 = c} =
      if c = 0 then 1 else if IsSquare c then 2 else 0 := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [if_pos rfl]
    have : Subsingleton {y : κ // y ^ 2 = 0} := ⟨fun a b ↦ Subtype.ext <| by
      have ha : a.1 = 0 := eq_zero_of_pow_eq_zero a.2
      have hb : b.1 = 0 := eq_zero_of_pow_eq_zero b.2
      rw [ha, hb]⟩
    have : Unique {y : κ // y ^ 2 = 0} :=
      { default := ⟨0, by simp⟩, uniq := fun a ↦ Subsingleton.elim _ _ }
    exact Fintype.card_unique
  · rw [if_neg hc0]
    by_cases hsq : IsSquare c
    · rw [if_pos hsq]
      obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hc0 (by simpa using hr)
      have hne : r ≠ -r := by
        intro h
        have : (2 : κ) * r = 0 := by linear_combination h
        exact (mul_ne_zero h2 hr0) this
      have hcard : Fintype.card {y : κ // y ^ 2 = c} = ({r, -r} : Finset κ).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hcard, Finset.card_pair hne]
    · rw [if_neg hsq]
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨y, hy⟩ ↦ hsq ⟨y, by rw [← sq, hy]⟩⟩

private lemma short_equation_iff (a b x y : κ) :
    (shortAff a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [shortAff, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add]

private lemma short_nonsingular_iff {a b : κ} [(shortAff a b).IsElliptic] (x y : κ) :
    (shortAff a b).Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  have hΔ : (shortAff a b).Δ ≠ 0 := (shortAff a b).coe_Δ' ▸ (shortAff a b).Δ'.ne_zero
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, short_equation_iff]

private noncomputable def shortPointEquivOption {a b : κ} [(shortAff a b).IsElliptic] :
    (shortAff a b).Point ≃
      Option (Σ x : κ, {y : κ // y ^ 2 = x ^ 3 + a * x + b}) where
  toFun
    | .zero => none
    | .some x y h => some ⟨x, y, (short_nonsingular_iff x y).mp h⟩
  invFun
    | none => .zero
    | some ⟨x, y, hy⟩ => .some x y ((short_nonsingular_iff x y).mpr hy)
  left_inv
    | .zero => rfl
    | .some _ _ _ => rfl
  right_inv
    | none => rfl
    | some ⟨_, _, _⟩ => rfl

private lemma card_short_point {a b : κ} [(shortAff a b).IsElliptic] :
    Nat.card (shortAff a b).Point =
      1 + ∑ x : κ, Fintype.card {y : κ // y ^ 2 = x ^ 3 + a * x + b} := by
  rw [Nat.card_congr (shortPointEquivOption (a := a) (b := b)), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_sigma, add_comm]

private lemma card_point_eq_of_isSquare {a b d : κ} (hd : d ≠ 0)
    [(shortAff a b).IsElliptic] [(shortAff (d ^ 2 * a) (d ^ 3 * b)).IsElliptic]
    (hsq : IsSquare d) :
    Nat.card (shortAff a b).Point =
      Nat.card (shortAff (d ^ 2 * a) (d ^ 3 * b)).Point := by
  obtain ⟨u, hu⟩ := hsq
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hd (by simpa using hu)
  have hu2 : u ^ 2 = d := by rw [sq, hu]
  refine Nat.card_congr
    { toFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some (d * x) (d * u * y) <| by
            rw [short_nonsingular_iff]
            have h1 := (short_nonsingular_iff x y).mp h
            linear_combination d ^ 3 * h1 + y ^ 2 * d ^ 2 * hu2
      invFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some (x / d) (y / (d * u)) <| by
            rw [short_nonsingular_iff]
            have h1 := (short_nonsingular_iff x y).mp h
            have hdu : d * u ≠ 0 := mul_ne_zero hd hu0
            rw [div_pow, mul_pow, hu2]
            field_simp [hd]
            linear_combination h1
      left_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [Point.some.injEq]
          have hdu : d * u ≠ 0 := mul_ne_zero hd hu0
          exact ⟨by field_simp [hd], by field_simp [hdu]⟩
      right_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [Point.some.injEq]
          have hdu : d * u ≠ 0 := mul_ne_zero hd hu0
          exact ⟨by field_simp [hd], by field_simp [hdu]⟩ }

private lemma card_point_add_twist_of_not_isSquare (h2 : (2 : κ) ≠ 0) {a b d : κ} (hd : d ≠ 0)
    [(shortAff a b).IsElliptic] [(shortAff (d ^ 2 * a) (d ^ 3 * b)).IsElliptic]
    (hnsq : ¬ IsSquare d) :
    Nat.card (shortAff a b).Point +
      Nat.card (shortAff (d ^ 2 * a) (d ^ 3 * b)).Point =
      2 * Nat.card κ + 2 := by
  rw [card_short_point, card_short_point, Nat.card_eq_fintype_card]
  have hreindex :
      (∑ x : κ, Fintype.card {y : κ // y ^ 2 = x ^ 3 + d ^ 2 * a * x + d ^ 3 * b}) =
      ∑ x : κ, Fintype.card {y : κ // y ^ 2 = d ^ 3 * (x ^ 3 + a * x + b)} := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ d hd).symm _ _ fun x ↦ ?_
    simp only [Equiv.mulLeft₀_symm_apply]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦ ?_)
    have hEq : x ^ 3 + d ^ 2 * a * x + d ^ 3 * b =
        d ^ 3 * ((d⁻¹ * x) ^ 3 + a * (d⁻¹ * x) + b) := by
      field_simp [hd]
    rw [hEq]
  rw [hreindex]
  have hsum :
      (∑ x : κ, Fintype.card {y : κ // y ^ 2 = x ^ 3 + a * x + b}) +
      (∑ x : κ, Fintype.card {y : κ // y ^ 2 = d ^ 3 * (x ^ 3 + a * x + b)}) =
      2 * Fintype.card κ := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x : κ,
        Fintype.card {y : κ // y ^ 2 = x ^ 3 + a * x + b} +
        Fintype.card {y : κ // y ^ 2 = d ^ 3 * (x ^ 3 + a * x + b)} = 2 := by
      intro x
      set c := x ^ 3 + a * x + b
      rw [card_sq_eq h2 c, card_sq_eq h2 (d ^ 3 * c)]
      by_cases hc : c = 0
      · simp [hc]
      · have hd3c : d ^ 3 * c ≠ 0 := mul_ne_zero (pow_ne_zero 3 hd) hc
        rw [if_neg hc, if_neg hd3c]
        have hd3_nsq : ¬ IsSquare (d ^ 3) := by
          rintro ⟨u, hu⟩
          apply hnsq
          refine ⟨u / d, ?_⟩
          field_simp [hd]
          linear_combination hu
        by_cases hcsq : IsSquare c
        · have hnot : ¬ IsSquare (d ^ 3 * c) := by
            rintro ⟨u, hu⟩
            obtain ⟨v, hv⟩ := hcsq
            have hv0 : v ≠ 0 := by rintro rfl; exact hc (by simpa using hv)
            apply hd3_nsq
            refine ⟨u / v, ?_⟩
            field_simp [hv0]
            linear_combination hu - d ^ 3 * hv
          rw [if_pos hcsq, if_neg hnot]
        · have hsq : IsSquare (d ^ 3 * c) :=
            isSquare_mul_of_not_isSquare h2 (pow_ne_zero 3 hd) hc hd3_nsq hcsq
          rw [if_neg hcsq, if_pos hsq]
    simp [hpt, mul_comm]
  omega

/-- Elementary pigeonhole contradiction: for a point `(x0, y0)` on `y^2 = x^3 + ax + b` over a
finite field `κ` of odd characteristic, the slope discriminant `Δm(m)` cannot be a nonzero square
for every `m ∈ κ` (otherwise the `2|κ|` distinct points `P1(m), P2(m) ∉ {0, Q}` would force
`|A(κ)| ≥ 2|κ| + 2`, contradicting `|A(κ)| ≤ 2|κ| + 1`). -/
private lemma pigeonhole_slope_false (h2 : (2 : κ) ≠ 0) {a b x0 y0 : κ}
    [(shortAff a b).IsElliptic] (hxy0 : y0 ^ 2 = x0 ^ 3 + a * x0 + b)
    (hnsq_ex : ∀ m : κ, IsSquare ((x0 - m ^ 2) ^ 2 - 4 * (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0)))
    (hzero_ex : ∀ m : κ, (x0 - m ^ 2) ^ 2 - 4 * (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0) ≠ 0) :
    False := by
  let A : WeierstrassCurve.Affine κ := shortAff a b
  let Δm : κ → κ := fun m ↦ (x0 - m ^ 2) ^ 2 - 4 * (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0)
  have hpoly : ∀ m X : κ, X ^ 3 + a * X + b - (m * (X - x0) - y0) ^ 2 =
      (X - x0) * (X ^ 2 + (x0 - m ^ 2) * X + (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0)) := by
    intro m X; linear_combination -hxy0
  choose r hr using hnsq_ex
  have hP1_ns : ∀ m : κ, A.Nonsingular ((-(x0 - m ^ 2) + r m) / 2)
      (m * (((-(x0 - m ^ 2) + r m) / 2) - x0) - y0) := fun m ↦ by
    set x1 := (-(x0 - m ^ 2) + r m) / 2
    rw [short_nonsingular_iff]
    have hq : x1 ^ 2 + (x0 - m ^ 2) * x1 + (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0) = 0 := by
      dsimp only [x1]
      have hrm : r m ^ 2 = Δm m := by rw [sq, ← hr m]
      dsimp only [Δm] at hrm
      field_simp [h2]
      linear_combination hrm
    linear_combination -(hpoly m x1) - (x1 - x0) * hq
  have hP2_ns : ∀ m : κ, A.Nonsingular ((-(x0 - m ^ 2) - r m) / 2)
      (m * (((-(x0 - m ^ 2) - r m) / 2) - x0) - y0) := fun m ↦ by
    set x2 := (-(x0 - m ^ 2) - r m) / 2
    rw [short_nonsingular_iff]
    have hq : x2 ^ 2 + (x0 - m ^ 2) * x2 + (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0) = 0 := by
      dsimp only [x2]
      have hrm : r m ^ 2 = Δm m := by rw [sq, ← hr m]
      dsimp only [Δm] at hrm
      field_simp [h2]
      linear_combination hrm
    linear_combination -(hpoly m x2) - (x2 - x0) * hq
  let P1 : κ → A.Point := fun m ↦
    Point.some ((-(x0 - m ^ 2) + r m) / 2) (m * (((-(x0 - m ^ 2) + r m) / 2) - x0) - y0) (hP1_ns m)
  let P2 : κ → A.Point := fun m ↦
    Point.some ((-(x0 - m ^ 2) - r m) / 2) (m * (((-(x0 - m ^ 2) - r m) / 2) - x0) - y0) (hP2_ns m)
  have hr_ne : ∀ m : κ, r m ≠ 0 := by
    intro m h0
    exact hzero_ex m (by rw [hr m, h0, mul_zero])
  have hQκ_ns : A.Nonsingular x0 y0 := (short_nonsingular_iff x0 y0).mpr hxy0
  let Qκ : A.Point := Point.some x0 y0 hQκ_ns
  have hsum_P : ∀ m : κ, P1 m + P2 m = Qκ := by
    intro m
    set x1 := (-(x0 - m ^ 2) + r m) / 2
    set y1 := m * (x1 - x0) - y0
    set x2 := (-(x0 - m ^ 2) - r m) / 2
    set y2 := m * (x2 - x0) - y0
    have hne : x1 ≠ x2 := by
      intro heq
      have hsub : x1 - x2 = r m := by dsimp only [x1, x2]; field_simp [h2]; ring
      rw [heq, sub_self] at hsub
      exact hr_ne m hsub.symm
    have hnn : ¬ (x1 = x2 ∧ y1 = A.negY x2 y2) := fun h ↦ hne h.1
    change Point.some x1 y1 _ + Point.some x2 y2 _ = Point.some x0 y0 hQκ_ns
    rw [Point.add_some hnn, Point.some.injEq]
    have hslope : A.slope x1 x2 y1 y2 = m := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
      have hsub : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
      dsimp only [y1, y2]
      field_simp [hsub]
      ring
    have hx_add : A.addX x1 x2 (A.slope x1 x2 y1 y2) = x0 := by
      rw [WeierstrassCurve.Affine.addX, hslope]
      simp only [A, zero_mul, add_zero, sub_zero]
      dsimp only [x1, x2]
      field_simp [h2]
      ring
    refine ⟨hx_add, ?_⟩
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, hx_add, hslope]
    simp only [A, zero_mul, sub_zero]
    dsimp only [y1]
    ring
  let f : κ × Bool → {P : A.Point // P ≠ 0 ∧ P ≠ Qκ} := fun ⟨m, b⟩ ↦
    match b with
    | true => ⟨P2 m, by
      refine ⟨by simp [P2], fun hq ↦ ?_⟩
      have h1 := hsum_P m
      rw [hq, add_eq_right] at h1
      simp [P1] at h1⟩
    | false => ⟨P1 m, by
      refine ⟨by simp [P1], fun hq ↦ ?_⟩
      have h1 := hsum_P m
      rw [hq, add_eq_left] at h1
      simp [P2] at h1⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ hEq
    have hval : (f (m₁, b₁)).1 = (f (m₂, b₂)).1 := congrArg Subtype.val hEq
    have hm_eq : m₁ = m₂ := by
      have hpair : (P1 m₁ = P1 m₂ ∧ P2 m₁ = P2 m₂) ∨ (P1 m₁ = P2 m₂ ∧ P2 m₁ = P1 m₂) := by
        cases b₁ <;> cases b₂ <;> change _ = _ at hval
        · left
          refine ⟨hval, ?_⟩
          have h1 := hsum_P m₁; have h2' := hsum_P m₂
          have hval' : P1 m₁ = P1 m₂ := hval
          rw [hval'] at h1
          exact add_left_cancel (h1.trans h2'.symm)
        · right
          refine ⟨hval, ?_⟩
          have h1 := hsum_P m₁; have h2' := hsum_P m₂
          have hval' : P1 m₁ = P2 m₂ := hval
          rw [hval', add_comm] at h1
          exact add_right_cancel (h1.trans h2'.symm)
        · right
          refine ⟨?_, hval⟩
          have h1 := hsum_P m₁; have h2' := hsum_P m₂
          have hval' : P2 m₁ = P1 m₂ := hval
          rw [hval', add_comm] at h1
          exact add_left_cancel (h1.trans h2'.symm)
        · left
          refine ⟨?_, hval⟩
          have h1 := hsum_P m₁; have h2' := hsum_P m₂
          have hval' : P2 m₁ = P2 m₂ := hval
          rw [hval'] at h1
          exact add_right_cancel (h1.trans h2'.symm)
      have hrecover : ∀ m : κ,
          ((-(x0 - m ^ 2) + r m) / 2 - (-(x0 - m ^ 2) - r m) / 2) ≠ 0 := by
        intro m h0
        have : (-(x0 - m ^ 2) + r m) / 2 - (-(x0 - m ^ 2) - r m) / 2 = r m := by
          field_simp [h2]; ring
        exact hr_ne m (this ▸ h0)
      rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · have hp1' := Point.some.inj hp1
        have hp2' := Point.some.inj hp2
        have hx_sub : (-(x0 - m₁ ^ 2) + r m₁) / 2 - (-(x0 - m₁ ^ 2) - r m₁) / 2 =
            (-(x0 - m₂ ^ 2) + r m₂) / 2 - (-(x0 - m₂ ^ 2) - r m₂) / 2 := by
          rw [hp1'.1, hp2'.1]
        have hy_sub : m₁ * ((-(x0 - m₁ ^ 2) + r m₁) / 2 - (-(x0 - m₁ ^ 2) - r m₁) / 2) =
            m₂ * ((-(x0 - m₂ ^ 2) + r m₂) / 2 - (-(x0 - m₂ ^ 2) - r m₂) / 2) := by
          linear_combination hp1'.2 - hp2'.2
        rw [← hx_sub] at hy_sub
        exact mul_right_cancel₀ (hrecover m₁) hy_sub
      · have hp1' := Point.some.inj hp1
        have hp2' := Point.some.inj hp2
        have hx_sub : (-(x0 - m₁ ^ 2) + r m₁) / 2 - (-(x0 - m₁ ^ 2) - r m₁) / 2 =
            -((-(x0 - m₂ ^ 2) + r m₂) / 2 - (-(x0 - m₂ ^ 2) - r m₂) / 2) := by
          rw [hp1'.1, hp2'.1]; ring
        have hy_sub : m₁ * ((-(x0 - m₁ ^ 2) + r m₁) / 2 - (-(x0 - m₁ ^ 2) - r m₁) / 2) =
            -(m₂ * ((-(x0 - m₂ ^ 2) + r m₂) / 2 - (-(x0 - m₂ ^ 2) - r m₂) / 2)) := by
          linear_combination hp1'.2 - hp2'.2
        rw [hx_sub] at hy_sub
        have hne2 : -((-(x0 - m₂ ^ 2) + r m₂) / 2 - (-(x0 - m₂ ^ 2) - r m₂) / 2) ≠ 0 :=
          neg_ne_zero.mpr (hrecover m₂)
        have hy_sub' : m₁ * (-((-(x0 - m₂ ^ 2) + r m₂) / 2 - (-(x0 - m₂ ^ 2) - r m₂) / 2)) =
            m₂ * (-((-(x0 - m₂ ^ 2) + r m₂) / 2 - (-(x0 - m₂ ^ 2) - r m₂) / 2)) := by
          linear_combination hy_sub
        exact mul_right_cancel₀ hne2 hy_sub'
    subst hm_eq
    have hpne : P1 m₁ ≠ P2 m₁ := by
      intro heq
      have heq' := Point.some.inj heq
      have hsub : (-(x0 - m₁ ^ 2) + r m₁) / 2 - (-(x0 - m₁ ^ 2) - r m₁) / 2 = r m₁ := by
        field_simp [h2]; ring
      have h0' : (-(x0 - m₁ ^ 2) + r m₁) / 2 - (-(x0 - m₁ ^ 2) - r m₁) / 2 = 0 :=
        sub_eq_zero.mpr heq'.1
      rw [h0'] at hsub
      exact hr_ne m₁ hsub.symm
    cases b₁ <;> cases b₂ <;> dsimp only [f] at hval
    · rfl
    · exact (hpne hval).elim
    · exact (hpne hval.symm).elim
    · rfl
  haveI : Finite A.Point :=
    Finite.of_equiv _ (shortPointEquivOption (a := a) (b := b)).symm
  have hle1 : 2 * Fintype.card κ ≤ Nat.card {P : A.Point // P ≠ 0 ∧ P ≠ Qκ} := by
    have h1 := Nat.card_le_card_of_injective f hf_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, mul_comm] at h1
    exact h1
  have hle2 : Nat.card {P : A.Point // P ≠ 0 ∧ P ≠ Qκ} + 2 ≤ Nat.card A.Point := by
    have hQne0 : Qκ ≠ 0 := by simp [Qκ]
    let g : {P : A.Point // P ≠ 0 ∧ P ≠ Qκ} ⊕ Bool → A.Point := fun
      | .inl ⟨P, _⟩ => P
      | .inr false => 0
      | .inr true => Qκ
    have hg_inj : Function.Injective g := by
      rintro (⟨P₁, hP₁⟩ | b₁) (⟨P₂, hP₂⟩ | b₂) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · cases b₂ <;> [exact (hP₁.1 h).elim; exact (hP₁.2 h).elim]
      · cases b₁ <;> [exact (hP₂.1 h.symm).elim; exact (hP₂.2 h.symm).elim]
      · cases b₁ <;> cases b₂
        · rfl
        · exact (hQne0 h.symm).elim
        · exact (hQne0 h).elim
        · rfl
    have h2' := Nat.card_le_card_of_injective g hg_inj
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h2'
    exact h2'
  have hle3 : Nat.card A.Point ≤ 2 * Fintype.card κ + 1 := by
    rw [card_short_point]
    have hpt : ∀ x : κ, Fintype.card {y : κ // y ^ 2 = x ^ 3 + a * x + b} ≤ 2 := by
      intro x
      rw [card_sq_eq h2]
      split_ifs <;> omega
    calc 1 + ∑ x : κ, Fintype.card {y : κ // y ^ 2 = x ^ 3 + a * x + b}
        ≤ 1 + ∑ _x : κ, 2 := Nat.add_le_add_left (Finset.sum_le_sum fun x _ ↦ hpt x) 1
      _ = 2 * Fintype.card κ + 1 := by simp [mul_comm, add_comm]
  omega

/-- Over a finite field `κ` of odd characteristic, if `κ' = κ(t)` is a quadratic extension with
`t^2 = d` (`d` nonsquare in `κ`), then `|A(κ')| = |A(κ)| * |D(κ)|` for `A : y^2 = x^3 + ax + b`
and its quadratic twist `D : y^2 = x^3 + d^2 a x + d^3 b`. -/
private lemma card_quad_ext_eq_mul (h2 : (2 : κ) ≠ 0) {κ' : Type*} [Field κ'] [Fintype κ']
    [DecidableEq κ'] [Algebra κ κ'] {a b d : κ} (hd : d ≠ 0) (hnsq : ¬ IsSquare d)
    (t : κ') (ht2 : t ^ 2 = algebraMap κ κ' d) (hfin : Module.finrank κ κ' = 2)
    [(shortAff a b).IsElliptic] [(shortAff (d ^ 2 * a) (d ^ 3 * b)).IsElliptic] :
    Nat.card ((shortAff a b).baseChange κ').Point =
      Nat.card (shortAff a b).Point *
        Nat.card (shortAff (d ^ 2 * a) (d ^ 3 * b)).Point := by
  let A : WeierstrassCurve.Affine κ := shortAff a b
  let D : WeierstrassCurve.Affine κ := shortAff (d ^ 2 * a) (d ^ 3 * b)
  let A' : WeierstrassCurve.Affine κ' := A.baseChange κ'
  haveI : A.IsElliptic := ‹(shortAff a b).IsElliptic›
  haveI : D.IsElliptic := ‹(shortAff (d ^ 2 * a) (d ^ 3 * b)).IsElliptic›
  haveI : A'.IsElliptic := by
    change (A.map (algebraMap κ κ')).IsElliptic
    infer_instance
  have ht0 : t ≠ 0 := by
    intro h0
    have : algebraMap κ κ' d = 0 := by rw [← ht2, h0, zero_pow (by norm_num)]
    exact hd ((map_eq_zero_iff (algebraMap κ κ') (RingHom.injective _)).mp this)
  have ht_not_mem : ∀ u : κ, algebraMap κ κ' u ≠ t := by
    intro u hu
    apply hnsq
    refine ⟨u, ?_⟩
    apply (algebraMap κ κ').injective
    rw [map_mul, hu, ← sq, ht2]
  have h2' : (2 : κ') ≠ 0 := by
    intro h0
    apply h2
    apply (algebraMap κ κ').injective
    rw [map_ofNat, map_zero]
    exact h0
  -- `{1, t}` is a `κ`-basis of `κ'`
  have hli : LinearIndependent κ ![((1 : κ')), t] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : algebraMap κ κ' (g 0) + algebraMap κ κ' (g 1) * t = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
    by_cases hg1 : g 1 = 0
    · have hg0 : g 0 = 0 := by
        rw [hg1, map_zero, zero_mul, add_zero] at hsum
        exact (map_eq_zero_iff _ (RingHom.injective _)).mp hsum
      intro i; fin_cases i <;> assumption
    · exfalso
      apply ht_not_mem (-g 0 / g 1)
      have hne : algebraMap κ κ' (g 1) ≠ 0 :=
        (map_ne_zero_iff _ (RingHom.injective _)).mpr hg1
      rw [map_div₀, map_neg]
      apply eq_of_sub_eq_zero
      field_simp [hne]
      linear_combination -hsum
  let bκ : Module.Basis (Fin 2) κ κ' :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
  have hb0 : bκ 0 = 1 := by simp [bκ]
  have hb1 : bκ 1 = t := by simp [bκ]
  have hrepr : ∀ z : κ', z = algebraMap κ κ' (bκ.repr z 0) + algebraMap κ κ' (bκ.repr z 1) * t := by
    intro z
    have h := (bκ.sum_repr z).symm
    simpa [Fin.sum_univ_two, Algebra.smul_def, hb0, hb1] using h
  have hrepr_unique : ∀ (u v : κ),
      bκ.repr (algebraMap κ κ' u + algebraMap κ κ' v * t) 0 = u ∧
      bκ.repr (algebraMap κ κ' u + algebraMap κ κ' v * t) 1 = v := by
    intro u v
    have h : algebraMap κ κ' u + algebraMap κ κ' v * t = u • bκ 0 + v • bκ 1 := by
      simp [Algebra.smul_def, hb0, hb1]
    rw [h, map_add, map_smul, map_smul]
    simp
  -- Construct the `κ`-algebra involution `σ : κ' →ₐ[κ] κ'` with `σ(u + v t) = u - v t`
  let σ : κ' →ₐ[κ] κ' :=
    { toFun := fun z ↦ algebraMap κ κ' (bκ.repr z 0) - algebraMap κ κ' (bκ.repr z 1) * t
      map_one' := by
        have h1 : (1 : κ') = algebraMap κ κ' 1 + algebraMap κ κ' 0 * t := by simp
        rw [h1, (hrepr_unique 1 0).1, (hrepr_unique 1 0).2]
        simp
      map_mul' := fun z w ↦ by
        set u₁ := bκ.repr z 0; set v₁ := bκ.repr z 1
        set u₂ := bκ.repr w 0; set v₂ := bκ.repr w 1
        have hz : z = algebraMap κ κ' u₁ + algebraMap κ κ' v₁ * t := hrepr z
        have hw : w = algebraMap κ κ' u₂ + algebraMap κ κ' v₂ * t := hrepr w
        have hzw : z * w =
            algebraMap κ κ' (u₁ * u₂ + v₁ * v₂ * d) +
            algebraMap κ κ' (u₁ * v₂ + v₁ * u₂) * t := by
          rw [hz, hw]
          simp only [map_add, map_mul]
          linear_combination algebraMap κ κ' v₁ * algebraMap κ κ' v₂ * ht2
        rw [hzw, (hrepr_unique _ _).1, (hrepr_unique _ _).2]
        simp only [map_add, map_mul]
        linear_combination -(algebraMap κ κ' v₁ * algebraMap κ κ' v₂ * ht2)
      map_zero' := by simp
      map_add' := fun z w ↦ by simp [map_add]; ring
      commutes' := fun u ↦ by
        have hu : algebraMap κ κ' u = algebraMap κ κ' u + algebraMap κ κ' 0 * t := by simp
        rw [hu, (hrepr_unique u 0).1, (hrepr_unique u 0).2]
        simp }
  have hσ_apply : ∀ u v : κ,
      σ (algebraMap κ κ' u + algebraMap κ κ' v * t) =
        algebraMap κ κ' u - algebraMap κ κ' v * t := fun u v ↦ by
    change algebraMap κ κ' (bκ.repr _ 0) - algebraMap κ κ' (bκ.repr _ 1) * t = _
    rw [(hrepr_unique u v).1, (hrepr_unique u v).2]
  have hσ_t : σ t = -t := by
    have ht' : t = algebraMap κ κ' 0 + algebraMap κ κ' 1 * t := by simp
    conv_lhs => rw [ht']
    rw [hσ_apply]
    simp
  have hσ_invol : ∀ z : κ', σ (σ z) = z := by
    intro z
    conv_lhs => rw [hrepr z, hσ_apply]
    have hsub : algebraMap κ κ' (bκ.repr z 0) - algebraMap κ κ' (bκ.repr z 1) * t =
        algebraMap κ κ' (bκ.repr z 0) + algebraMap κ κ' (-(bκ.repr z 1)) * t := by
      simp [sub_eq_add_neg]
    rw [hsub, hσ_apply]
    simp only [map_neg, neg_mul, sub_neg_eq_add]
    exact (hrepr z).symm
  have hσ_fix : ∀ z : κ', σ z = z ↔ ∃ u : κ, algebraMap κ κ' u = z := by
    intro z
    constructor
    · intro hz
      have h0 : σ z = algebraMap κ κ' (bκ.repr z 0) - algebraMap κ κ' (bκ.repr z 1) * t := rfl
      rw [hz] at h0
      have h1 : (2 : κ') * algebraMap κ κ' (bκ.repr z 1) * t = 0 := by
        have hrz := hrepr z
        linear_combination h0 - hrz
      have hv0 : algebraMap κ κ' (bκ.repr z 1) = 0 := by
        rcases mul_eq_zero.mp h1 with h2v | ht0'
        · exact (mul_eq_zero.mp h2v).resolve_left h2'
        · exact (ht0 ht0').elim
      refine ⟨bκ.repr z 0, ?_⟩
      conv_rhs => rw [hrepr z, hv0, zero_mul, add_zero]
    · rintro ⟨u, rfl⟩
      exact σ.commutes u
  have hσ_neg : ∀ z : κ', σ z = -z ↔ ∃ v : κ, algebraMap κ κ' v * t = z := by
    intro z
    constructor
    · intro hz
      have h0 : σ z = algebraMap κ κ' (bκ.repr z 0) - algebraMap κ κ' (bκ.repr z 1) * t := rfl
      rw [hz] at h0
      have h1 : (2 : κ') * algebraMap κ κ' (bκ.repr z 0) = 0 := by
        have hrz := hrepr z
        linear_combination -(hrz + h0)
      have hu0 : algebraMap κ κ' (bκ.repr z 0) = 0 := (mul_eq_zero.mp h1).resolve_left h2'
      refine ⟨bκ.repr z 1, ?_⟩
      conv_rhs => rw [hrepr z, hu0, zero_add]
    · rintro ⟨v, rfl⟩
      rw [map_mul, σ.commutes, hσ_t, mul_neg]
  -- Induced group involution `σP` on `A'.Point`
  let σP : A'.Point →+ A'.Point := WeierstrassCurve.Affine.Point.map (W' := A) σ
  have hσP_some : ∀ (x y : κ') (h : A'.Nonsingular x y),
      σP (Point.some x y h) =
        Point.some (σ x) (σ y) ((A.baseChange_nonsingular σ.injective x y).mpr h) :=
    fun _ _ _ ↦ rfl
  have hσP_invol : ∀ P : A'.Point, σP (σP P) = P := by
    intro P
    cases P with
    | zero => rfl
    | some x y h =>
      rw [hσP_some, hσP_some]
      simp only [Point.some.injEq, hσ_invol, and_self]
  have hA'_eq : ∀ x y : κ',
      A'.Nonsingular x y ↔ y ^ 2 = x ^ 3 + algebraMap κ κ' a * x + algebraMap κ κ' b := by
    intro x y
    have hΔ' : A'.Δ ≠ 0 := A'.coe_Δ' ▸ A'.Δ'.ne_zero
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ',
      WeierstrassCurve.Affine.equation_iff]
    simp [A', A, shortAff, WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
      WeierstrassCurve.Affine.baseChange]
  have hA'_neg : ∀ (x y : κ') (h : A'.Nonsingular x y),
      -(Point.some x y h) = Point.some x (-y) ((hA'_eq x (-y)).mpr (by
        rw [neg_sq]; exact (hA'_eq x y).mp h)) := by
    intro x y h
    change Point.some x (A'.negY x y) _ = _
    simp only [Point.some.injEq, WeierstrassCurve.Affine.negY, A', A, shortAff,
      WeierstrassCurve.toAffine, WeierstrassCurve.baseChange, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, map_zero, zero_mul, sub_zero, true_and]
  -- Define the norm homomorphism `α(P) = P + σP(P)`
  let α : A'.Point →+ A'.Point := AddMonoidHom.id _ + σP
  -- Step 1: `α.ker ≃ D.Point` (via `Equiv.ofBijective` on `D.Point → α.ker`)
  have hker_card : Nat.card α.ker = Nat.card D.Point := by
    let g : D.Point → α.ker := fun Q ↦ match Q with
      | .zero => ⟨0, by simp [α]⟩
      | .some x y h =>
        let x' : κ' := algebraMap κ κ' (x / d)
        let y' : κ' := algebraMap κ κ' (y / d ^ 2) * t
        have hns : A'.Nonsingular x' y' := by
          rw [hA'_eq]
          have hxy := (short_nonsingular_iff x y).mp h
          have hd' : algebraMap κ κ' d ≠ 0 :=
            (map_ne_zero_iff _ (RingHom.injective _)).mpr hd
          have hxy' : (algebraMap κ κ' y) ^ 2 =
              (algebraMap κ κ' x) ^ 3 +
              (algebraMap κ κ' d) ^ 2 * algebraMap κ κ' a * algebraMap κ κ' x +
              (algebraMap κ κ' d) ^ 3 * algebraMap κ κ' b := by
            simpa only [map_add, map_mul, map_pow] using congrArg (algebraMap κ κ') hxy
          dsimp only [x', y']
          rw [mul_pow, ht2, map_div₀, map_div₀, map_pow]
          field_simp [hd']
          linear_combination hxy'
        ⟨.some x' y' hns, by
          change Point.some x' y' hns + σP (.some x' y' hns) = 0
          have hσx : σ x' = x' := σ.commutes _
          have hσy : σ y' = -y' := by
            dsimp only [y']; rw [map_mul, σ.commutes, hσ_t, mul_neg]
          have hneg : σP (.some x' y' hns) = -(.some x' y' hns) := by
            rw [hσP_some, hA'_neg, Point.some.injEq]
            exact ⟨hσx, hσy⟩
          rw [hneg, add_neg_cancel]⟩
    symm
    refine Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
    · intro Q₁ Q₂ hQ
      have hval := congrArg Subtype.val hQ
      cases Q₁ with
      | zero =>
        cases Q₂ with
        | zero => rfl
        | some _ _ _ => exact absurd hval (by simp [g])
      | some x₁ y₁ h₁ =>
        cases Q₂ with
        | zero => exact absurd hval (by simp [g])
        | some x₂ y₂ h₂ =>
          simp only [g, Point.some.injEq] at hval ⊢
          have hx : x₁ / d = x₂ / d := (algebraMap κ κ').injective hval.1
          have hy : y₁ / d ^ 2 = y₂ / d ^ 2 :=
            (algebraMap κ κ').injective (mul_right_cancel₀ ht0 hval.2)
          exact ⟨by rw [← div_mul_cancel₀ x₁ hd, ← div_mul_cancel₀ x₂ hd, hx],
            by rw [← div_mul_cancel₀ y₁ (pow_ne_zero 2 hd),
              ← div_mul_cancel₀ y₂ (pow_ne_zero 2 hd), hy]⟩
    · rintro ⟨P, hP⟩
      cases P with
      | zero => exact ⟨.zero, rfl⟩
      | some x y h =>
        have hσneg : σP (.some x y h) = -(.some x y h) :=
          eq_neg_of_add_eq_zero_right hP
        rw [hσP_some, hA'_neg, Point.some.injEq] at hσneg
        obtain ⟨u, hu⟩ := (hσ_fix x).mp hσneg.1
        obtain ⟨v, hv⟩ := (hσ_neg y).mp hσneg.2
        have hnsD : D.Nonsingular (d * u) (d ^ 2 * v) := by
          rw [short_nonsingular_iff]
          apply (algebraMap κ κ').injective
          have hxy := (hA'_eq x y).mp h
          rw [← hu, ← hv] at hxy
          simp only [map_add, map_mul, map_pow]
          linear_combination (algebraMap κ κ' d) ^ 3 * hxy -
            (algebraMap κ κ' v) ^ 2 * (algebraMap κ κ' d) ^ 3 * ht2
        refine ⟨.some (d * u) (d ^ 2 * v) hnsD, Subtype.ext ?_⟩
        simp only [g, Point.some.injEq]
        exact ⟨by rw [mul_div_cancel_left₀ _ hd]; exact hu,
          by rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hd)]; exact hv⟩
  -- Step 2: `α.range = {P | σP P = P}` via pigeonhole on slopes `m : κ`!
  have hrange_eq : ∀ Q : A'.Point, Q ∈ α.range ↔ σP Q = Q := by
    intro Q
    constructor
    · rintro ⟨P, rfl⟩
      simp only [α, AddMonoidHom.add_apply, AddMonoidHom.id_apply, map_add, hσP_invol, add_comm]
    · intro hQ
      cases Q with
      | zero => exact ⟨0, by simp [α]; rfl⟩
      | some X0 Y0 h0 =>
        rw [hσP_some, Point.some.injEq] at hQ
        obtain ⟨x0, hx0⟩ := (hσ_fix X0).mp hQ.1
        obtain ⟨y0, hy0⟩ := (hσ_fix Y0).mp hQ.2
        have hxy0 : y0 ^ 2 = x0 ^ 3 + a * x0 + b := by
          apply (algebraMap κ κ').injective
          have h := (hA'_eq X0 Y0).mp h0
          rw [← hx0, ← hy0] at h
          simpa only [map_add, map_mul, map_pow] using h
        let Δm : κ → κ := fun m ↦
          (x0 - m ^ 2) ^ 2 - 4 * (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0)
        have hpoly : ∀ (m X : κ),
            X ^ 3 + a * X + b - (m * (X - x0) - y0) ^ 2 =
              (X - x0) * (X ^ 2 + (x0 - m ^ 2) * X + (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0)) := by
          intro m X
          linear_combination -hxy0
        by_cases hnsq_ex : ∃ m : κ, ¬ IsSquare (Δm m)
        · obtain ⟨m, hm⟩ := hnsq_ex
          have hΔm0 : Δm m ≠ 0 := fun h0 ↦ hm (h0 ▸ ⟨0, by simp⟩)
          have hprod_sq : IsSquare (d * Δm m) :=
            isSquare_mul_of_not_isSquare h2 hd hΔm0 hnsq hm
          obtain ⟨r, hr⟩ := hprod_sq
          have hr0 : r ≠ 0 := by
            rintro rfl
            exact (mul_ne_zero hd hΔm0) (by simpa using hr)
          set c : κ := r / d
          have hc0 : c ≠ 0 := div_ne_zero hr0 hd
          have hc2 : c ^ 2 * d = Δm m := by
            dsimp only [c]
            field_simp [hd]
            linear_combination -hr
          set x1 : κ' := (-(algebraMap κ κ' (x0 - m ^ 2)) + algebraMap κ κ' c * t) / 2
          set y1 : κ' := algebraMap κ κ' m * (x1 - X0) - Y0
          have hq1 : x1 ^ 2 + algebraMap κ κ' (x0 - m ^ 2) * x1 +
              algebraMap κ κ' (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0) = 0 := by
            have hhc2 : (algebraMap κ κ' c) ^ 2 * algebraMap κ κ' d = algebraMap κ κ' (Δm m) := by
              simpa only [map_mul, map_pow] using congrArg (algebraMap κ κ') hc2
            have hΔm' : algebraMap κ κ' (Δm m) =
                (algebraMap κ κ' (x0 - m ^ 2)) ^ 2 -
                  4 * algebraMap κ κ' (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0) := by
              simp only [Δm, map_sub, map_pow, map_mul, map_ofNat]
            dsimp only [x1]
            field_simp [h2']
            have hct : (algebraMap κ κ' c * t) ^ 2 = algebraMap κ κ' (Δm m) := by
              rw [mul_pow, ht2, hhc2]
            simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hΔm' ⊢
            linear_combination hct + hΔm'
          have hns1 : A'.Nonsingular x1 y1 := by
            rw [hA'_eq]
            have hxy0' : Y0 ^ 2 = X0 ^ 3 + algebraMap κ κ' a * X0 + algebraMap κ κ' b :=
              (hA'_eq X0 Y0).mp h0
            have hpoly' : x1 ^ 3 + algebraMap κ κ' a * x1 + algebraMap κ κ' b - y1 ^ 2 =
                (x1 - X0) * (x1 ^ 2 + algebraMap κ κ' (x0 - m ^ 2) * x1 +
                  algebraMap κ κ' (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0)) := by
              dsimp only [y1]
              rw [← hx0, ← hy0] at hxy0' ⊢
              simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
              linear_combination -hxy0'
            linear_combination -hpoly' - (x1 - X0) * hq1
          have hσx1 : σ x1 = (-(algebraMap κ κ' (x0 - m ^ 2)) - algebraMap κ κ' c * t) / 2 := by
            dsimp only [x1]
            rw [map_div₀, map_add, map_neg, map_mul, σ.commutes, σ.commutes, map_ofNat, hσ_t]
            ring
          have hσy1 : σ y1 = algebraMap κ κ' m * (σ x1 - X0) - Y0 := by
            dsimp only [y1]
            rw [map_sub, map_mul, map_sub, σ.commutes, hQ.1, hQ.2]
          have hne_x : x1 ≠ σ x1 := by
            intro heq
            have hsub : x1 - σ x1 = algebraMap κ κ' c * t := by
              rw [hσx1]; dsimp only [x1]; field_simp [h2']; ring
            have h0' : x1 - σ x1 = 0 := sub_eq_zero.mpr heq
            rw [h0'] at hsub
            exact mul_ne_zero ((map_ne_zero_iff _ (RingHom.injective _)).mpr hc0) ht0 hsub.symm
          have hnn : ¬ (x1 = σ x1 ∧ y1 = A'.negY (σ x1) (σ y1)) := fun h ↦ hne_x h.1
          refine ⟨Point.some x1 y1 hns1, ?_⟩
          change Point.some x1 y1 hns1 + σP (Point.some x1 y1 hns1) = Point.some X0 Y0 h0
          rw [hσP_some, Point.add_some hnn, Point.some.injEq]
          have hslope : A'.slope x1 (σ x1) y1 (σ y1) = algebraMap κ κ' m := by
            rw [WeierstrassCurve.Affine.slope_of_X_ne hne_x, hσy1]
            dsimp only [y1]
            have hsub : x1 - σ x1 ≠ 0 := sub_ne_zero.mpr hne_x
            field_simp [hsub]
            ring
          have hx_add : A'.addX x1 (σ x1) (A'.slope x1 (σ x1) y1 (σ y1)) = X0 := by
            rw [WeierstrassCurve.Affine.addX, hslope, hσx1]
            simp only [A', A, shortAff, WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
              WeierstrassCurve.Affine.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
              map_zero, zero_mul, add_zero, sub_zero]
            dsimp only [x1]
            rw [← hx0]
            simp only [map_sub, map_pow]
            field_simp [h2']
            ring
          refine ⟨hx_add, ?_⟩
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, hx_add, hslope]
          simp only [A', A, shortAff, WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
            WeierstrassCurve.Affine.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
            map_zero, zero_mul, sub_zero]
          dsimp only [y1]
          ring
        · push Not at hnsq_ex
          by_cases hzero_ex : ∃ m : κ, Δm m = 0
          · obtain ⟨m, hm0⟩ := hzero_ex
            set x1 : κ := -(x0 - m ^ 2) / 2
            set y1 : κ := m * (x1 - x0) - y0
            have hq1 : x1 ^ 2 + (x0 - m ^ 2) * x1 + (x0 ^ 2 + a + 2 * m * y0 + m ^ 2 * x0) = 0 := by
              dsimp only [x1, Δm] at hm0 ⊢
              field_simp [h2]
              linear_combination -hm0
            have hxy1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := by
              have hp := hpoly m x1
              linear_combination -hp - (x1 - x0) * hq1
            have hderiv : 3 * x1 ^ 2 + a = 2 * m * y1 := by
              dsimp only [y1]
              dsimp only [x1, Δm] at hm0 ⊢
              field_simp [h2]
              linear_combination -hm0
            have hy1_ne : y1 ≠ 0 := by
              intro hy10
              have hf0 : x1 ^ 3 + a * x1 + b = 0 := by rw [← hxy1, hy10, zero_pow (by norm_num)]
              have hf'0 : 3 * x1 ^ 2 + a = 0 := by rw [hderiv, hy10, mul_zero]
              have ha_eq : a = -3 * x1 ^ 2 := by linear_combination hf'0
              have hb_eq : b = 2 * x1 ^ 3 := by linear_combination hf0 - x1 * ha_eq
              have hΔ_eq : A.Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
                simp only [A, shortAff, WeierstrassCurve.toAffine, WeierstrassCurve.Δ,
                  WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
                ring
              have hΔ0 : A.Δ = 0 := by rw [hΔ_eq, ha_eq, hb_eq]; ring
              exact (A.coe_Δ' ▸ A.Δ'.ne_zero) hΔ0
            set X1 : κ' := algebraMap κ κ' x1
            set Y1 : κ' := algebraMap κ κ' y1
            have hns1 : A'.Nonsingular X1 Y1 := by
              rw [hA'_eq]
              simpa only [X1, Y1, map_add, map_mul, map_pow] using congrArg (algebraMap κ κ') hxy1
            have hσ1 : σP (Point.some X1 Y1 hns1) = Point.some X1 Y1 hns1 := by
              rw [hσP_some, Point.some.injEq]
              exact ⟨σ.commutes x1, σ.commutes y1⟩
            have hY1_ne : Y1 ≠ A'.negY X1 Y1 := by
              simp only [WeierstrassCurve.Affine.negY, A', A, shortAff, WeierstrassCurve.toAffine,
                WeierstrassCurve.baseChange, WeierstrassCurve.Affine.baseChange,
                WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, map_zero, zero_mul, sub_zero]
              intro h
              have : (2 : κ') * Y1 = 0 := by linear_combination h
              exact mul_ne_zero h2' ((map_ne_zero_iff _ (RingHom.injective _)).mpr hy1_ne) this
            have hnn : ¬ (X1 = X1 ∧ Y1 = A'.negY X1 Y1) := fun h ↦ hY1_ne h.2
            refine ⟨Point.some X1 Y1 hns1, ?_⟩
            change Point.some X1 Y1 hns1 + σP (Point.some X1 Y1 hns1) = Point.some X0 Y0 h0
            rw [hσ1, Point.add_some hnn, Point.some.injEq]
            have hslope : A'.slope X1 X1 Y1 Y1 = algebraMap κ κ' m := by
              rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hY1_ne, WeierstrassCurve.Affine.negY]
              simp only [A', A, shortAff, WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
                WeierstrassCurve.Affine.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, map_zero, zero_mul, add_zero, sub_zero]
              rw [sub_neg_eq_add, ← two_mul]
              have h2Y1 : (2 : κ') * Y1 ≠ 0 :=
                mul_ne_zero h2' ((map_ne_zero_iff _ (RingHom.injective _)).mpr hy1_ne)
              rw [div_eq_iff h2Y1]
              have hd' := congrArg (algebraMap κ κ') hderiv
              simp only [map_add, map_mul, map_pow, map_ofNat] at hd'
              dsimp only [X1, Y1]
              linear_combination hd'
            have hx_add : A'.addX X1 X1 (A'.slope X1 X1 Y1 Y1) = X0 := by
              rw [WeierstrassCurve.Affine.addX, hslope]
              simp only [A', A, shortAff, WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
                WeierstrassCurve.Affine.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                map_zero, zero_mul, add_zero, sub_zero]
              rw [← hx0]
              dsimp only [X1, x1]
              rw [map_div₀, map_neg, map_sub, map_pow, map_ofNat]
              field_simp [h2']
              ring
            refine ⟨hx_add, ?_⟩
            rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.negY, hx_add, hslope]
            simp only [A', A, shortAff, WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
              WeierstrassCurve.Affine.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
              map_zero, zero_mul, sub_zero]
            rw [← hx0, ← hy0]
            dsimp only [X1, Y1, y1]
            simp only [map_sub, map_mul]
            ring
          · push Not at hzero_ex
            exact (pigeonhole_slope_false h2 hxy0 hnsq_ex hzero_ex).elim
  -- Step 3: `α.range ≃ A.Point`
  have hrange_card : Nat.card α.range = Nat.card A.Point := by
    let ι : A.Point → α.range := fun P ↦ match P with
      | .zero => ⟨0, (hrange_eq 0).mpr (map_zero σP)⟩
      | .some x y h =>
        have hns' : A'.Nonsingular (algebraMap κ κ' x) (algebraMap κ κ' y) := by
          rw [hA'_eq]
          simpa only [map_add, map_mul, map_pow] using
            congrArg (algebraMap κ κ') ((short_nonsingular_iff x y).mp h)
        ⟨Point.some (algebraMap κ κ' x) (algebraMap κ κ' y) hns', (hrange_eq _).mpr <| by
          rw [hσP_some, Point.some.injEq]
          exact ⟨σ.commutes x, σ.commutes y⟩⟩
    symm
    refine Nat.card_congr (Equiv.ofBijective ι ⟨?_, ?_⟩)
    · intro P₁ P₂ hP
      have hval := congrArg Subtype.val hP
      cases P₁ with
      | zero =>
        cases P₂ with
        | zero => rfl
        | some _ _ _ => exact absurd hval (by simp [ι])
      | some x₁ y₁ h₁ =>
        cases P₂ with
        | zero => exact absurd hval (by simp [ι])
        | some x₂ y₂ h₂ =>
          simp only [ι, Point.some.injEq] at hval ⊢
          exact ⟨(algebraMap κ κ').injective hval.1, (algebraMap κ κ').injective hval.2⟩
    · rintro ⟨Q, hQ⟩
      cases Q with
      | zero => exact ⟨.zero, rfl⟩
      | some X Y h =>
        have hσ := (hrange_eq (.some X Y h)).mp hQ
        rw [hσP_some, Point.some.injEq] at hσ
        obtain ⟨x, hx⟩ := (hσ_fix X).mp hσ.1
        obtain ⟨y, hy⟩ := (hσ_fix Y).mp hσ.2
        have hnsA : A.Nonsingular x y := by
          rw [short_nonsingular_iff]
          apply (algebraMap κ κ').injective
          have hxy := (hA'_eq X Y).mp h
          rw [← hx, ← hy] at hxy
          simpa only [map_add, map_mul, map_pow] using hxy
        refine ⟨.some x y hnsA, Subtype.ext ?_⟩
        simp only [ι, Point.some.injEq]
        exact ⟨hx, hy⟩
  -- Step 4: First isomorphism theorem gives `|A'.Point| = |α.ker| * |α.range| = |D.Point| * |A.Point|`
  have hlag : Nat.card A'.Point = Nat.card α.ker * Nat.card (A'.Point ⧸ α.ker) := by
    rw [mul_comm]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup α.ker.toSubgroup)
  have hquot : Nat.card (A'.Point ⧸ α.ker) = Nat.card α.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange α).toEquiv
  rw [hlag, hquot, hker_card, hrange_card, mul_comm]

end FiniteFieldCount

/- ### Section 2: Finitely supported arithmetic functions with positive value at 1 -/

section FinSuppPos

private def FinSuppPos (f : ArithmeticFunction ℤ) : Prop :=
  ∃ S : Finset ℕ, (∀ n ∉ S, f (n + 1) = 0) ∧ 0 < ∑ n ∈ S, (f (n + 1) : ℚ) / (n + 1)

private lemma finSuppPos_one : FinSuppPos (1 : ArithmeticFunction ℤ) := by
  refine ⟨{0}, fun n hn ↦ ?_, by simp⟩
  have hne : n + 1 ≠ 1 := by
    intro h; exact hn (Finset.mem_singleton.mpr (by omega))
  exact ArithmeticFunction.one_apply_ne hne

private lemma finSuppPos_mul {f g : ArithmeticFunction ℤ}
    (hf : FinSuppPos f) (hg : FinSuppPos g) : FinSuppPos (f * g) := by
  obtain ⟨S, hS, hSpos⟩ := hf
  obtain ⟨T, hT, hTpos⟩ := hg
  let U : Finset ℕ := (S ×ˢ T).image fun p ↦ (p.1 + 1) * (p.2 + 1) - 1
  have hU : ∀ n ∉ U, (f * g) (n + 1) = 0 := by
    intro n hn
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hmul; exact Nat.succ_ne_zero n hmul.symm
    have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact Nat.succ_ne_zero n hmul.symm
    by_cases ha : a - 1 ∈ S
    · by_cases hb : b - 1 ∈ T
      · exfalso
        apply hn
        refine Finset.mem_image.mpr ⟨(a - 1, b - 1), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
        have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0)
        have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)
        rw [ha1, hb1, hmul, Nat.add_sub_cancel]
      · have : g b = 0 := by
          have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)
          rw [← hb1]; exact hT _ hb
        rw [this, mul_zero]
    · have : f a = 0 := by
        have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0)
        rw [← ha1]; exact hS _ ha
      rw [this, zero_mul]
  have hsum_eq :
      (∑ n ∈ U, ((f * g) (n + 1) : ℚ) / (n + 1)) =
        (∑ i ∈ S, (f (i + 1) : ℚ) / (i + 1)) * (∑ j ∈ T, (g (j + 1) : ℚ) / (j + 1)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hfiber :
        (∑ p ∈ S ×ˢ T, (f (p.1 + 1) : ℚ) / (p.1 + 1) * ((g (p.2 + 1) : ℚ) / (p.2 + 1))) =
        ∑ n ∈ U, ∑ p ∈ (S ×ˢ T).filter (fun p ↦ (p.1 + 1) * (p.2 + 1) - 1 = n),
          (f (p.1 + 1) : ℚ) / (p.1 + 1) * ((g (p.2 + 1) : ℚ) / (p.2 + 1)) := by
      rw [Finset.sum_fiberwise_of_maps_to]
      intro p hp
      exact Finset.mem_image_of_mem _ hp
    rw [hfiber]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ArithmeticFunction.mul_apply, Int.cast_sum, Finset.sum_div]
    let emb : ℕ × ℕ ↪ ℕ × ℕ :=
      ⟨fun p ↦ (p.1 + 1, p.2 + 1), fun p q h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (by omega) (by omega)⟩
    have hsub :
        ((S ×ˢ T).filter (fun p ↦ (p.1 + 1) * (p.2 + 1) - 1 = n)).map emb ⊆
        (n + 1).divisorsAntidiagonal := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨_, hmul⟩ := Finset.mem_filter.mp hp
      refine Nat.mem_divisorsAntidiagonal.mpr ⟨?_, Nat.succ_ne_zero n⟩
      have hpos : 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      change (p.1 + 1) * (p.2 + 1) = n + 1
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨_, hmul⟩ := Finset.mem_filter.mp hp
      have hmul' : (p.1 + 1) * (p.2 + 1) = n + 1 := by
        have hpos : 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      have hcast : ((n : ℚ) + 1) = ((p.1 : ℚ) + 1) * ((p.2 : ℚ) + 1) := by
        exact_mod_cast hmul'.symm
      change ((f (p.1 + 1) * g (p.2 + 1) : ℤ) : ℚ) / ((n : ℚ) + 1) =
        (f (p.1 + 1) : ℚ) / ((p.1 : ℚ) + 1) * ((g (p.2 + 1) : ℚ) / ((p.2 : ℚ) + 1))
      push_cast
      rw [hcast, mul_div_mul_comm]
    · intro ⟨a, b⟩ hab hnot
      obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
      have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hmul; exact Nat.succ_ne_zero n hmul.symm
      have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact Nat.succ_ne_zero n hmul.symm
      by_cases ha : a - 1 ∈ S
      · by_cases hb : b - 1 ∈ T
        · exfalso
          apply hnot
          refine Finset.mem_map.mpr ⟨(a - 1, b - 1), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩, ?_⟩
          · have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0)
            have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)
            rw [ha1, hb1, hmul, Nat.add_sub_cancel]
          · change (a - 1 + 1, b - 1 + 1) = (a, b)
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0),
              Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)]
        · have : g b = 0 := by
            rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)]; exact hT _ hb
          simp [this]
      · have : f a = 0 := by
          rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0)]; exact hS _ ha
        simp [this]
  exact ⟨U, hU, hsum_eq ▸ mul_pos hSpos hTpos⟩

private lemma finSuppPos_prod {ι : Type*} (B : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ i ∈ B, FinSuppPos (f i)) : FinSuppPos (∏ i ∈ B, f i) := by
  induction B using Finset.induction_on with
  | empty => simpa using finSuppPos_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact finSuppPos_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finSuppPos_ofPowerSeries_poly {q : ℕ} (hq : 1 < q) (P : ℤ[X])
    (hdeg : ∀ k, 2 < k → P.coeff k = 0)
    (hpos : 0 < (P.coeff 0 : ℚ) + (P.coeff 1 : ℚ) / q + (P.coeff 2 : ℚ) / (q : ℚ) ^ 2) :
    FinSuppPos (ArithmeticFunction.ofPowerSeries q (P : PowerSeries ℤ)) := by
  let S : Finset ℕ := {0, q - 1, q ^ 2 - 1}
  have hS : ∀ n ∉ S, ArithmeticFunction.ofPowerSeries q (P : PowerSeries ℤ) (n + 1) = 0 := by
    intro n hn
    rw [ArithmeticFunction.ofPowerSeries_apply hq]
    by_cases hex : ∃ k, q ^ k = n + 1
    · obtain ⟨k, hk⟩ := hex
      rw [← hk, (Nat.pow_right_injective hq).extend_apply, Polynomial.coeff_coe]
      apply hdeg k
      by_contra hle
      push Not at hle
      apply hn
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [pow_zero] at hk
        have : n = 0 := by omega
        subst this; simp [S]
      · simp only [pow_one] at hk
        have : n = q - 1 := by omega
        subst this; simp [S]
      · have : n = q ^ 2 - 1 := by omega
        subst this; simp [S]
    · rw [Function.extend_apply' _ _ _ hex, Pi.zero_apply]
  have hqlt : q < q ^ 2 := by nlinarith
  have h01 : (0 : ℕ) ≠ q - 1 := by omega
  have h02 : (0 : ℕ) ≠ q ^ 2 - 1 := by omega
  have h12 : q - 1 ≠ q ^ 2 - 1 := by omega
  have hsum :
      (∑ n ∈ S, (ArithmeticFunction.ofPowerSeries q (P : PowerSeries ℤ) (n + 1) : ℚ) / (n + 1)) =
        (P.coeff 0 : ℚ) + (P.coeff 1 : ℚ) / q + (P.coeff 2 : ℚ) / (q : ℚ) ^ 2 := by
    dsimp only [S]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    have hq1 : q - 1 + 1 = q := by omega
    have hq2 : q ^ 2 - 1 + 1 = q ^ 2 := by omega
    have hc0 : ArithmeticFunction.ofPowerSeries q (P : PowerSeries ℤ) 1 = P.coeff 0 := by
      simpa only [pow_zero, Polynomial.coeff_coe] using
        ArithmeticFunction.ofPowerSeries_apply_pow hq (P : PowerSeries ℤ) 0
    have hc1 : ArithmeticFunction.ofPowerSeries q (P : PowerSeries ℤ) (q - 1 + 1) = P.coeff 1 := by
      rw [hq1]
      simpa only [pow_one, Polynomial.coeff_coe] using
        ArithmeticFunction.ofPowerSeries_apply_pow hq (P : PowerSeries ℤ) 1
    have hc2 : ArithmeticFunction.ofPowerSeries q (P : PowerSeries ℤ) (q ^ 2 - 1 + 1) = P.coeff 2 := by
      rw [hq2]
      simpa only [Polynomial.coeff_coe] using
        ArithmeticFunction.ofPowerSeries_apply_pow hq (P : PowerSeries ℤ) 2
    rw [zero_add, hc0, hc1, hc2]
    have hcq1 : ((q - 1 : ℕ) : ℚ) + 1 = (q : ℚ) := by exact_mod_cast hq1
    have hcq2 : ((q ^ 2 - 1 : ℕ) : ℚ) + 1 = (q : ℚ) ^ 2 := by exact_mod_cast hq2
    rw [hcq1, hcq2]
    simp [add_assoc]
  exact ⟨S, hS, hsum ▸ hpos⟩

private lemma localPolynomial_finSuppPos_and_inv
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]
    (W : WeierstrassCurve L)
    (hfin : Finite (IsLocalRing.ResidueField R)) :
    let q := Nat.card (IsLocalRing.ResidueField R)
    let P := W.localPolynomial R
    FinSuppPos (ArithmeticFunction.ofPowerSeries q (P : PowerSeries ℤ)) ∧
    ArithmeticFunction.ofPowerSeries q (P : PowerSeries ℤ) * W.localEulerFactor R = 1 ∧
    (W.localPowerSeries R).constantCoeff = 1 := by
  intro q P
  have hq : 1 < q := Finite.one_lt_card
  have hP_const : (P : PowerSeries ℤ).constantCoeff = 1 := by
    simp only [P, WeierstrassCurve.localPolynomial]
    split_ifs <;> simp
  have hinv : ArithmeticFunction.ofPowerSeries q (P : PowerSeries ℤ) * W.localEulerFactor R = 1 := by
    simp only [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries]
    rw [← map_mul]
    have hmul : (P : PowerSeries ℤ) * PowerSeries.invOfUnit (P : PowerSeries ℤ) 1 = 1 :=
      PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 (by simpa using hP_const)
    rw [hmul, map_one]
  have hlps_const : (W.localPowerSeries R).constantCoeff = 1 := by
    simp only [WeierstrassCurve.localPowerSeries]
    simpa using PowerSeries.constantCoeff_invOfUnit (P : PowerSeries ℤ) 1
  refine ⟨?_, hinv, hlps_const⟩
  apply finSuppPos_ofPowerSeries_poly hq P
  · intro k hk
    simp only [P, WeierstrassCurve.localPolynomial]
    split_ifs
    · have h1 : (1 : ℤ[X]).coeff k = 0 := by rw [coeff_one]; exact if_neg (by omega)
      have h2 : (C ((q : ℤ) + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ)) * X).coeff k = 0 := by
        rw [coeff_C_mul_X]; exact if_neg (by omega)
      have h3 : (C (q : ℤ) * X ^ 2).coeff k = 0 := by
        rw [coeff_C_mul_X_pow]; exact if_neg (by omega)
      rw [coeff_add, coeff_sub, h1, h2, h3]
      ring
    · rw [coeff_sub, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega), sub_zero]
    · rw [coeff_add, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega), add_zero]
    · rw [coeff_one, if_neg (by omega)]
  · have hqpos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
    have hq1 : (1 : ℚ) < q := by exact_mod_cast hq
    simp only [P, WeierstrassCurve.localPolynomial]
    split_ifs with hgood hsplit hmult
    · have hcard_pos : 0 < Nat.card ((W.minimal R).reduction R).toAffine.Point := by
        haveI : Finite ((W.minimal R).reduction R).toAffine.Point := by
          let toOpt : ((W.minimal R).reduction R).toAffine.Point →
              Option (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R) := fun
            | .zero => none
            | .some x y _ => some (x, y)
          refine Finite.of_injective toOpt ?_
          rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h <;> simp [toOpt] at h ⊢
          exact h
        haveI : Nonempty ((W.minimal R).reduction R).toAffine.Point := ⟨0⟩
        exact Nat.card_pos
      have hc0 : (1 - C ((q : ℤ) + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ)) * X +
          C (q : ℤ) * X ^ 2).coeff 0 = 1 := by simp [coeff_one]
      have hc1 : (1 - C ((q : ℤ) + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ)) * X +
          C (q : ℤ) * X ^ 2).coeff 1 = -((q : ℤ) + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ)) := by
        simp [coeff_one]
      have hc2 : (1 - C ((q : ℤ) + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ)) * X +
          C (q : ℤ) * X ^ 2).coeff 2 = (q : ℤ) := by
        simp [coeff_one]
      rw [hc0, hc1, hc2]
      push_cast
      have heval : (1 : ℚ) + (-((q : ℚ) + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℚ))) / q +
          (q : ℚ) / (q : ℚ) ^ 2 = (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℚ) / q := by
        field_simp [hqpos.ne']
        ring
      rw [heval]
      exact div_pos (by exact_mod_cast hcard_pos) hqpos
    · simp only [coeff_sub, coeff_one, coeff_X]
      norm_num
      rw [neg_div, ← sub_eq_add_neg, sub_pos, div_lt_one hqpos]
      exact hq1
    · simp only [coeff_add, coeff_one, coeff_X]
      norm_num
      positivity
    · simp only [coeff_one]
      norm_num

end FinSuppPos

/-! ### Section 3: Good reduction and explicit local polynomial over a DVR with `6 ∈ Rˣ` -/

section LocalGoodReduction

/-- An admissible change of variables over a field preserves the cardinality of affine points
of an elliptic Weierstrass curve. -/
private lemma card_point_variableChange {κ : Type*} [Field κ] (W : WeierstrassCurve κ)
    [W.IsElliptic] (C : VariableChange κ) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hCW : (C • W).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, variableChange_Δ]
    exact IsUnit.mul (by simp) (W.isElliptic_iff.mp ‹W.IsElliptic›)
  have heq_iff : ∀ x y : κ, (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation ((C.u : κ) ^ 2 * x + C.r)
        ((C.u : κ) ^ 3 * y + (C.u : κ) ^ 2 * C.s * x + C.t) := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
    have hu6 : ((C.u : κ) ^ 6) ≠ 0 := pow_ne_zero 6 C.u.ne_zero
    have hident :
        ((C.u : κ) ^ 3 * y + (C.u : κ) ^ 2 * C.s * x + C.t) ^ 2 +
          W.a₁ * ((C.u : κ) ^ 2 * x + C.r) *
            ((C.u : κ) ^ 3 * y + (C.u : κ) ^ 2 * C.s * x + C.t) +
          W.a₃ * ((C.u : κ) ^ 3 * y + (C.u : κ) ^ 2 * C.s * x + C.t) -
          (((C.u : κ) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : κ) ^ 2 * x + C.r) ^ 2 +
            W.a₄ * ((C.u : κ) ^ 2 * x + C.r) + W.a₆) =
        (C.u : κ) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
          (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
      simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
      ring
    change _ = 0 ↔ _ = 0
    rw [hident, mul_eq_zero]
    simp [hu6]
  let φ : (C • W).toAffine.Point → W.toAffine.Point := fun P ↦ match P with
    | .zero => .zero
    | .some x y h =>
      Point.some ((C.u : κ) ^ 2 * x + C.r)
        ((C.u : κ) ^ 3 * y + (C.u : κ) ^ 2 * C.s * x + C.t)
        (W.toAffine.equation_iff_nonsingular.mp
          ((heq_iff x y).mp ((C • W).toAffine.equation_iff_nonsingular.mpr h)))
  refine Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)
  · intro P₁ P₂ hP
    cases P₁ with
    | zero =>
      cases P₂ with
      | zero => rfl
      | some _ _ _ => exact absurd hP (by simp [φ])
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero => exact absurd hP (by simp [φ])
      | some x₂ y₂ h₂ =>
        simp only [φ, Point.some.injEq] at hP ⊢
        have hu2 : (C.u : κ) ^ 2 ≠ 0 := pow_ne_zero 2 C.u.ne_zero
        have hu3 : (C.u : κ) ^ 3 ≠ 0 := pow_ne_zero 3 C.u.ne_zero
        have hx : x₁ = x₂ := by
          have : (C.u : κ) ^ 2 * (x₁ - x₂) = 0 := by linear_combination hP.1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu2)
        subst hx
        have hy : y₁ = y₂ := by
          have : (C.u : κ) ^ 3 * (y₁ - y₂) = 0 := by linear_combination hP.2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu3)
        exact ⟨rfl, hy⟩
  · intro Q
    cases Q with
    | zero => exact ⟨.zero, rfl⟩
    | some X Y h =>
      let x := (X - C.r) / (C.u : κ) ^ 2
      let y := (Y - (C.u : κ) ^ 2 * C.s * x - C.t) / (C.u : κ) ^ 3
      have hu2 : (C.u : κ) ^ 2 ≠ 0 := pow_ne_zero 2 C.u.ne_zero
      have hu3 : (C.u : κ) ^ 3 ≠ 0 := pow_ne_zero 3 C.u.ne_zero
      have hX : (C.u : κ) ^ 2 * x + C.r = X := by
        dsimp only [x]; rw [mul_div_cancel₀ _ hu2, sub_add_cancel]
      have hY : (C.u : κ) ^ 3 * y + (C.u : κ) ^ 2 * C.s * x + C.t = Y := by
        dsimp only [y]; rw [mul_div_cancel₀ _ hu3]; ring
      have hns : (C • W).toAffine.Nonsingular x y :=
        (C • W).toAffine.equation_iff_nonsingular.mp <|
          (heq_iff x y).mpr <| by
            rw [hX, hY]; exact W.toAffine.equation_iff_nonsingular.mpr h
      refine ⟨Point.some x y hns, ?_⟩
      simp only [φ, Point.some.injEq]
      exact ⟨hX, hY⟩

/-- Mapping a Weierstrass curve along a ring isomorphism preserves the cardinality of affine points. -/
private lemma card_point_map_ringEquiv {κ₁ κ₂ : Type*} [Field κ₁] [Field κ₂]
    (e : κ₁ ≃+* κ₂) (W : WeierstrassCurve κ₁) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  let φ : W.toAffine.Point → (W.map e.toRingHom).toAffine.Point := fun P ↦ match P with
    | .zero => .zero
    | .some x y h =>
      Point.some (e x) (e y) ((W.toAffine.map_nonsingular e.injective x y).mpr h)
  symm
  refine Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)
  · intro P₁ P₂ hP
    cases P₁ with
    | zero =>
      cases P₂ with
      | zero => rfl
      | some _ _ _ => exact absurd hP (by simp [φ])
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero => exact absurd hP (by simp [φ])
      | some x₂ y₂ h₂ =>
        have hP' := Point.some.inj hP
        rw [Point.some.injEq]
        exact ⟨e.injective hP'.1, e.injective hP'.2⟩
  · intro Q
    cases Q with
    | zero => exact ⟨.zero, rfl⟩
    | some x y h =>
      have h' : W.toAffine.Nonsingular (e.symm x) (e.symm y) := by
        rw [← W.toAffine.map_nonsingular (f := e.toRingHom) e.injective]
        simpa using h
      refine ⟨Point.some (e.symm x) (e.symm y) h', ?_⟩
      simp [φ]

/-- Over a DVR `R` with `2, 3 ∈ Rˣ` (i.e. `2 ≠ 0` and `3 ≠ 0` in the residue field), any short
Weierstrass model `W_int = ⟨0, 0, 0, a_R, b_R⟩` with unit discriminant is already minimal,
has good reduction, and its `localPolynomial` is explicitly computed from `shortAff ā b̄`. -/
private lemma localPolynomial_short_good {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]
    (h2 : (2 : IsLocalRing.ResidueField R) ≠ 0) (h3 : (3 : IsLocalRing.ResidueField R) ≠ 0)
    (a_R b_R : R) (hΔ : IsUnit (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a_R, a₆ := b_R } :
      WeierstrassCurve R).Δ)) :
    let W_int : WeierstrassCurve R := ⟨0, 0, 0, a_R, b_R⟩
    let W : WeierstrassCurve L := W_int.baseChange L
    let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
    let N : ℤ := Nat.card (shortAff (IsLocalRing.residue R a_R) (IsLocalRing.residue R b_R)).Point
    W.localPolynomial R = 1 - C (q + 1 - N) * X + C q * X ^ 2 := by
  intro W_int W q N
  have h2u : IsUnit (2 : R) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    exact h2 (by simpa [map_ofNat] using (IsLocalRing.residue_eq_zero_iff (2 : R)).mpr hmem)
  have h3u : IsUnit (3 : R) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    exact h3 (by simpa [map_ofNat] using (IsLocalRing.residue_eq_zero_iff (3 : R)).mpr hmem)
  have hval_le_one : ∀ x : L,
      IsDedekindDomain.HeightOneSpectrum.valuation L (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 →
      ∃ r : R, algebraMap R L r = x := by
    intro x hx
    rcases ValuationRing.isInteger_or_isInteger R x with ⟨r, hr⟩ | ⟨b, hb⟩
    · exact ⟨r, hr⟩
    · by_cases hb0 : b = 0
      · refine ⟨0, ?_⟩
        rw [hb0, map_zero] at hb
        simp [inv_eq_zero.mp hb.symm]
      · have hbv_ge : 1 ≤ IsDedekindDomain.HeightOneSpectrum.valuation L
            (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R L b) := by
          rw [hb, map_inv₀]
          have hx0 : IsDedekindDomain.HeightOneSpectrum.valuation L
              (IsDiscreteValuationRing.maximalIdeal R) x ≠ 0 := by
            intro h0
            have hxzero : x = 0 := (Valuation.zero_iff _).mp h0
            rw [hxzero, inv_zero] at hb
            exact hb0 ((FaithfulSMul.algebraMap_injective R L) (by simpa using hb))
          exact (one_le_inv₀ (zero_lt_iff.mpr hx0)).mpr hx
        have hbv_eq : IsDedekindDomain.HeightOneSpectrum.valuation L
            (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R L b) = 1 :=
          le_antisymm (IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := L) _ b) hbv_ge
        have hbu : IsUnit b := by
          rw [← IsLocalRing.notMem_maximalIdeal]
          intro hmem
          have hlt := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)
            (IsDiscreteValuationRing.maximalIdeal R) b).mpr hmem
          exact hlt.ne hbv_eq
        refine ⟨(hbu.unit⁻¹ : Rˣ), ?_⟩
        have h1 : algebraMap R L (hbu.unit⁻¹ : Rˣ) * algebraMap R L b = 1 := by
          rw [← map_mul, show ((hbu.unit⁻¹ : Rˣ) : R) * b = 1 from hbu.unit.inv_mul, map_one]
        rw [hb] at h1
        have hx0 : x ≠ 0 := by
          intro h0; rw [h0, inv_zero, mul_zero] at h1; exact zero_ne_one h1
        exact mul_right_cancel₀ (inv_ne_zero hx0) (h1.trans (mul_inv_cancel₀ hx0).symm)
  have hW_int : IsIntegral R W := ⟨⟨W_int, rfl⟩⟩
  have hW_val : IsDedekindDomain.HeightOneSpectrum.valuation L
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1 := by
    have hΔeq : W.Δ = algebraMap R L W_int.Δ := by simp [W, WeierstrassCurve.baseChange]
    rw [hΔeq]
    refine le_antisymm (IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ W_int.Δ) ?_
    by_contra hlt
    push Not at hlt
    have hmem := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
      (IsDiscreteValuationRing.maximalIdeal R) W_int.Δ).mp hlt
    exact (IsLocalRing.notMem_maximalIdeal.mpr hΔ) hmem
  set W' := W.minimal R
  set C := (W.exists_isMinimal R).choose
  have hW'_eq : W' = C • W := rfl
  have hW'_min : IsMinimal R W' := inferInstance
  have hW'_val : IsDedekindDomain.HeightOneSpectrum.valuation L
      (IsDiscreteValuationRing.maximalIdeal R) W'.Δ = 1 := by
    have hle1 : (valuation_Δ_aux R W' : WithZero (Multiplicative ℤ)) ≤ 1 := (valuation_Δ_aux R W').2
    have hauxW : (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) = 1 := by
      rw [valuation_Δ_aux_eq_of_isIntegral (hW := hW_int), hW_val]
    have hge1 : (1 : WithZero (Multiplicative ℤ)) ≤ valuation_Δ_aux R W' := by
      have hCW_int : IsIntegral R (C⁻¹ • W') := by
        rw [hW'_eq, inv_smul_smul]; exact hW_int
      have hmax := hW'_min.val_Δ_maximal.2 (j := C⁻¹) hCW_int
      have haux_inv : (valuation_Δ_aux R (C⁻¹ • W') : WithZero (Multiplicative ℤ)) = 1 := by
        rw [hW'_eq, inv_smul_smul]; exact hauxW
      have haux_one : valuation_Δ_aux R ((1 : VariableChange L) • W') = valuation_Δ_aux R W' := by
        rw [one_smul]
      have hle_sub : valuation_Δ_aux R ((1 : VariableChange L) • W') ≤
          valuation_Δ_aux R (C⁻¹ • W') := by
        change (valuation_Δ_aux R ((1 : VariableChange L) • W') : WithZero (Multiplicative ℤ)) ≤
          (valuation_Δ_aux R (C⁻¹ • W') : WithZero (Multiplicative ℤ))
        rw [haux_one, haux_inv]; exact hle1
      have hge_sub := hmax hle_sub
      change (valuation_Δ_aux R (C⁻¹ • W') : WithZero (Multiplicative ℤ)) ≤
        (valuation_Δ_aux R ((1 : VariableChange L) • W') : WithZero (Multiplicative ℤ)) at hge_sub
      rwa [haux_one, haux_inv] at hge_sub
    have heq := le_antisymm hle1 hge1
    rwa [valuation_Δ_aux_eq_of_isIntegral] at heq
  have hgood : W'.HasGoodReduction R := ⟨hW'_val⟩
  have hCu_val : IsDedekindDomain.HeightOneSpectrum.valuation L
      (IsDiscreteValuationRing.maximalIdeal R) (C.u : L) = 1 := by
    have hΔ' : W'.Δ = (C.u : L)⁻¹ ^ 12 * W.Δ := by
      rw [hW'_eq, variableChange_Δ, Units.val_inv_eq_inv_val]
    have hv := congrArg (IsDedekindDomain.HeightOneSpectrum.valuation L
      (IsDiscreteValuationRing.maximalIdeal R)) hΔ'
    rw [hW'_val, map_mul, map_pow, hW_val, mul_one] at hv
    set v := IsDedekindDomain.HeightOneSpectrum.valuation L
      (IsDiscreteValuationRing.maximalIdeal R) (C.u : L)
    have hv_inv : (v⁻¹) ^ 12 = 1 := by simpa [v] using hv.symm
    have hv0 : v ≠ 0 := by
      intro h0; rw [h0, inv_zero, zero_pow (by norm_num)] at hv_inv; exact zero_ne_one hv_inv
    obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp hv0
    have hpow : Multiplicative.toAdd (n⁻¹ ^ 12) = 0 := by
      have : ((n⁻¹ ^ 12 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = 1 := by
        simpa [← hn, WithZero.coe_inv, WithZero.coe_pow] using hv_inv
      have h1 : n⁻¹ ^ 12 = 1 := WithZero.coe_injective this
      rw [h1, toAdd_one]
    simp only [toAdd_pow, toAdd_inv, nsmul_eq_mul, Nat.cast_ofNat] at hpow
    have hto0 : Multiplicative.toAdd n = 0 := by omega
    have hn1 : n = 1 := by rw [← ofAdd_toAdd n, hto0, ofAdd_zero]
    rw [← hn, hn1, WithZero.coe_one]
  obtain ⟨u_R, hu_R⟩ := hval_le_one (C.u : L) hCu_val.le
  obtain ⟨u_inv_R, hu_inv_R⟩ := hval_le_one (C.u : L)⁻¹ (by
    rw [map_inv₀, hCu_val, inv_one])
  have hu_mul : u_R * u_inv_R = 1 := FaithfulSMul.algebraMap_injective R L (by
    rw [map_mul, map_one, hu_R, hu_inv_R, mul_inv_cancel₀ C.u.ne_zero])
  let u_unit : Rˣ := ⟨u_R, u_inv_R, hu_mul, mul_comm u_R u_inv_R ▸ hu_mul⟩
  have hCu_eq : algebraMap R L (u_unit : R) = (C.u : L) := hu_R
  have ha1W : W.a₁ = 0 := by simp [W, W_int, WeierstrassCurve.baseChange]
  have ha2W : W.a₂ = 0 := by simp [W, W_int, WeierstrassCurve.baseChange]
  have ha3W : W.a₃ = 0 := by simp [W, W_int, WeierstrassCurve.baseChange]
  let M := W'.integralModel R
  have hMa1 : algebraMap R L M.a₁ = W'.a₁ := integralModel_a₁_eq R W'
  have hMa2 : algebraMap R L M.a₂ = W'.a₂ := integralModel_a₂_eq R W'
  have hMa3 : algebraMap R L M.a₃ = W'.a₃ := integralModel_a₃_eq R W'
  have h2inv : algebraMap R L ((h2u.unit⁻¹ : Rˣ) : R) * (2 : L) = 1 := by
    have h : algebraMap R L ((h2u.unit⁻¹ : Rˣ) : R) * algebraMap R L (2 : R) = 1 := by
      rw [← map_mul, show ((h2u.unit⁻¹ : Rˣ) : R) * (2 : R) = 1 from h2u.unit.inv_mul, map_one]
    simpa only [map_ofNat] using h
  have h3inv : algebraMap R L ((h3u.unit⁻¹ : Rˣ) : R) * (3 : L) = 1 := by
    have h : algebraMap R L ((h3u.unit⁻¹ : Rˣ) : R) * algebraMap R L (3 : R) = 1 := by
      rw [← map_mul, show ((h3u.unit⁻¹ : Rˣ) : R) * (3 : R) = 1 from h3u.unit.inv_mul, map_one]
    simpa only [map_ofNat] using h
  let s_R : R := (h2u.unit⁻¹ : Rˣ) * (u_unit * M.a₁)
  have hs_R : algebraMap R L s_R = C.s := by
    have h1 : W'.a₁ = (C.u : L)⁻¹ * (2 * C.s) := by
      rw [hW'_eq, variableChange_a₁, ha1W, zero_add, Units.val_inv_eq_inv_val]
    have h2' : algebraMap R L (u_unit * M.a₁) = 2 * C.s := by
      rw [map_mul, hCu_eq, hMa1, h1, mul_inv_cancel_left₀ C.u.ne_zero]
    dsimp only [s_R]
    rw [map_mul, h2', ← mul_assoc, h2inv, one_mul]
  let r_R : R := (h3u.unit⁻¹ : Rˣ) * (u_unit ^ 2 * M.a₂ + s_R ^ 2)
  have hr_R : algebraMap R L r_R = C.r := by
    have h1 : W'.a₂ = (C.u : L)⁻¹ ^ 2 * (3 * C.r - C.s ^ 2) := by
      rw [hW'_eq, variableChange_a₂, ha1W, ha2W]; simp [Units.val_inv_eq_inv_val]
    have h2' : algebraMap R L (u_unit ^ 2 * M.a₂ + s_R ^ 2) = 3 * C.r := by
      rw [map_add, map_mul, map_pow, map_pow, hCu_eq, hMa2, hs_R, h1]
      field_simp [C.u.ne_zero]
      ring
    dsimp only [r_R]
    rw [map_mul, h2', ← mul_assoc, h3inv, one_mul]
  let t_R : R := (h2u.unit⁻¹ : Rˣ) * (u_unit ^ 3 * M.a₃)
  have ht_R : algebraMap R L t_R = C.t := by
    have h1 : W'.a₃ = (C.u : L)⁻¹ ^ 3 * (2 * C.t) := by
      rw [hW'_eq, variableChange_a₃, ha1W, ha3W]; simp [Units.val_inv_eq_inv_val]
    have h2' : algebraMap R L (u_unit ^ 3 * M.a₃) = 2 * C.t := by
      rw [map_mul, map_pow, hCu_eq, hMa3, h1]
      field_simp [C.u.ne_zero]
    dsimp only [t_R]
    rw [map_mul, h2', ← mul_assoc, h2inv, one_mul]
  let C_R : VariableChange R := ⟨u_unit, r_R, s_R, t_R⟩
  have hC_map : C_R.map (algebraMap R L) = C := by
    cases hC : C with | mk cu cr cs ct =>
    simp only [VariableChange.map, C_R]
    congr 1
    · ext; simpa [hC] using hCu_eq
    · simpa [hC] using hr_R
    · simpa [hC] using hs_R
    · simpa [hC] using ht_R
  have hM_eq : M = C_R • W_int := by
    have hbase : M.map (algebraMap R L) = (C_R • W_int).map (algebraMap R L) := by
      rw [← WeierstrassCurve.map_variableChange, hC_map]
      exact (baseChange_integralModel_eq R W').trans hW'_eq
    have hinj := FaithfulSMul.algebraMap_injective R L
    ext
    · exact hinj (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₁ hbase)
    · exact hinj (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₂ hbase)
    · exact hinj (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₃ hbase)
    · exact hinj (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₄ hbase)
    · exact hinj (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₆ hbase)
  have hred_eq : W'.reduction R =
      (C_R.map (IsLocalRing.residue R)) • (W_int.map (IsLocalRing.residue R)) := by
    rw [WeierstrassCurve.reduction, show W'.integralModel R = M from rfl, hM_eq,
      WeierstrassCurve.map_variableChange]
  have hred_ell : (W_int.map (IsLocalRing.residue R)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact hΔ.map (IsLocalRing.residue R)
  have hcard : Nat.card (W'.reduction R).toAffine.Point =
      Nat.card (shortAff (IsLocalRing.residue R a_R) (IsLocalRing.residue R b_R)).Point := by
    rw [hred_eq, card_point_variableChange]
    congr 2
  rw [WeierstrassCurve.localPolynomial, if_pos hgood]
  simp only [q, N, W', hcard]

end LocalGoodReduction

/-! ### Section 4: Residue fields of adic completions and Northcott finiteness -/

section CompletionResidueField

/-- The canonical ring isomorphism
`𝓞 K ⧸ p.asIdeal ≃+* IsLocalRing.ResidueField (p.adicCompletionIntegers K)`. -/
private noncomputable def completionResidueEquiv (K : Type*) [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ p.asIdeal) ≃+* IsLocalRing.ResidueField (p.adicCompletionIntegers K) := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (p.adicCompletionIntegers K) :=
    (IsLocalRing.residue (p.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (p.adicCompletionIntegers K))
  have hker : RingHom.ker φ = p.asIdeal := by
    ext r
    simp only [RingHom.mem_ker, RingHom.comp_apply, φ,
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
      HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := p),
      HeightOneSpectrum.valuation_of_algebraMap]
    constructor
    · intro hne
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem p r).mp
        (lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one p r) hne)
    · intro hmem
      exact ((HeightOneSpectrum.intValuation_lt_one_iff_mem p r).mpr hmem).ne
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hnhds : {z : p.adicCompletion K | Valued.v (z - (x : p.adicCompletion K)) < 1} ∈
        nhds (x : p.adicCompletion K) := by
      rw [Valued.mem_nhds]
      exact ⟨1, fun z hz ↦ by simpa using hz⟩
    obtain ⟨k, hk⟩ := (HeightOneSpectrum.denseRange_algebraMap (v := p) (K := K)).exists_mem_open
      isOpen_interior ⟨(x : p.adicCompletion K), mem_interior_iff_mem_nhds.mpr hnhds⟩
    have hkx : Valued.v (algebraMap K (p.adicCompletion K) k - (x : p.adicCompletion K)) < 1 :=
      interior_subset (s := {z : p.adicCompletion K | Valued.v (z - (x : p.adicCompletion K)) < 1}) hk
    have hkv : p.valuation K k ≤ 1 := by
      have hx1 : Valued.v (x : p.adicCompletion K) ≤ 1 := x.2
      have h1 : Valued.v (algebraMap K (p.adicCompletion K) k) ≤ 1 := by
        have hsub : algebraMap K (p.adicCompletion K) k =
            (algebraMap K (p.adicCompletion K) k - (x : p.adicCompletion K)) +
              (x : p.adicCompletion K) := by ring
        rw [hsub]
        exact (Valuation.map_add _ _ _).trans (max_le hkx.le hx1)
      simpa [HeightOneSpectrum.algebraMap_adicCompletion,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using h1
    have hk_mem : k ∈ p.valuationSubringAtPrime K := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hkv
    rw [← ValuationSubring.mem_toSubring,
      HeightOneSpectrum.valuationSubringAtPrime_toSubring] at hk_mem
    obtain ⟨a, s, hs, hkas⟩ := hk_mem
    have : p.asIdeal.IsMaximal := p.isMaximal
    letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    have hsbar : Ideal.Quotient.mk p.asIdeal s ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk p.asIdeal s)⁻¹
    have hsu : s * u - 1 ∈ p.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hu,
        mul_inv_cancel₀ hsbar, sub_self]
    refine ⟨a * u, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hdiff_lt : Valued.v (((algebraMap (𝓞 K) (p.adicCompletionIntegers K) (a * u) - x :
        p.adicCompletionIntegers K) : p.adicCompletion K)) < 1 := by
      have hsplit : ((algebraMap (𝓞 K) (p.adicCompletionIntegers K) (a * u) - x :
          p.adicCompletionIntegers K) : p.adicCompletion K) =
          (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K (a * u) - k)) +
          (algebraMap K (p.adicCompletion K) k - (x : p.adicCompletion K)) := by
        rw [AddSubgroupClass.coe_sub, map_sub,
          HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
        have hcoe : (algebraMap K (p.adicCompletion K)) ((algebraMap (𝓞 K) K) (a * u)) =
            ((algebraMap (𝓞 K) K (a * u) : K) : p.adicCompletion K) := rfl
        rw [hcoe]
        ring
      rw [hsplit]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hkx)
      have hval_k : Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K (a * u) - k)) =
          p.valuation K (algebraMap (𝓞 K) K (a * u) - k) :=
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := p) _
      rw [hval_k]
      have hsubk : algebraMap (𝓞 K) K (a * u) - k =
          algebraMap (𝓞 K) K (a * (s * u - 1)) / algebraMap (𝓞 K) K s := by
        have hs0 : (algebraMap (𝓞 K) K s) ≠ 0 := by
          intro h0; exact hs (by
            have : s = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0)
            rw [this]; exact p.asIdeal.zero_mem)
        have hkas' : k = algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K s := by
          simpa [div_eq_mul_inv] using hkas
        rw [hkas']
        simp only [map_mul, map_sub, map_one]
        field_simp [hs0]
      rw [hsubk, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap]
      have hvs : p.intValuation s = 1 :=
        le_antisymm (HeightOneSpectrum.intValuation_le_one p s) (by
          by_contra hlt; push Not at hlt
          exact hs ((HeightOneSpectrum.intValuation_lt_one_iff_mem p s).mp hlt))
      rw [hvs, div_one]
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem p _).mpr
        (Ideal.mul_mem_left _ a hsu)
    exact hdiff_lt.ne
  exact (Ideal.quotientEquivAlgOfEq ℤ hker.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

private lemma completionResidueEquiv_mk (K : Type*) [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    completionResidueEquiv K p (Ideal.Quotient.mk p.asIdeal r) =
      IsLocalRing.residue (p.adicCompletionIntegers K)
        (algebraMap (𝓞 K) (p.adicCompletionIntegers K) r) := rfl

private lemma completionResidueField_finite (K : Type*) [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := by
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  have hfin : Finite (𝓞 K ⧸ p.asIdeal) :=
    Submodule.finiteQuotientOfFreeOfRankEq (p.asIdeal.restrictScalars ℤ)
      (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) _ p.ne_bot)
  exact Finite.of_equiv _ (completionResidueEquiv K p).toEquiv

private lemma northcott_completionResidueCard (K : Type*) [Field K] [NumberField K] :
    Northcott (fun p : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))) := by
  refine ⟨fun B ↦ ?_⟩
  have hBne : (B.factorial : 𝓞 K) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos B).ne'
  have hfin := Ideal.finite_factors (I := Ideal.span {(B.factorial : 𝓞 K)}) (by
    simpa [Ideal.span_singleton_eq_bot] using hBne)
  refine hfin.subset fun p hp ↦ ?_
  simp only [Set.mem_setOf_eq] at hp ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  haveI : Finite (𝓞 K ⧸ p.asIdeal) :=
    Submodule.finiteQuotientOfFreeOfRankEq (p.asIdeal.restrictScalars ℤ)
      (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) _ p.ne_bot)
  have hcard : Nat.card (𝓞 K ⧸ p.asIdeal) =
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) :=
    Nat.card_congr (completionResidueEquiv K p).toEquiv
  have hq_le : Ideal.absNorm p.asIdeal ≤ B := by
    have : Ideal.absNorm p.asIdeal = Nat.card (𝓞 K ⧸ p.asIdeal) := rfl
    omega
  have hq_pos : 0 < Ideal.absNorm p.asIdeal := by
    have : Ideal.absNorm p.asIdeal = Nat.card (𝓞 K ⧸ p.asIdeal) := rfl
    rw [this]; exact Nat.card_pos
  have hdvd : Ideal.absNorm p.asIdeal ∣ B.factorial := Nat.dvd_factorial hq_pos hq_le
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ p.asIdeal.absNorm_mem

end CompletionResidueField

/- ### Section 5: Quadratic prime splitting, local Euler matching, and global factorization -/

section GlobalFactorization

/-- Polynomial substitution identity at an inert prime:
if `a_F = a_A ^ 2 - 2 * q`, then
`ofPowerSeries (q ^ 2) (1 - a_F T + q^2 T^2) =
 ofPowerSeries q (1 - a_A T + q T^2) * ofPowerSeries q (1 + a_A T + q T^2)`. -/
private lemma inert_ofPowerSeries_poly_eq {q : ℕ} {a_A a_F : ℤ}
    (ha : a_F = a_A ^ 2 - 2 * (q : ℤ)) :
    let PA : ℤ[X] := 1 - C a_A * X + C (q : ℤ) * X ^ 2
    let PD : ℤ[X] := 1 + C a_A * X + C (q : ℤ) * X ^ 2
    let PF : ℤ[X] := 1 - C a_F * X + C ((q : ℤ) ^ 2) * X ^ 2
    ArithmeticFunction.ofPowerSeries (q ^ 2) (PF : PowerSeries ℤ) =
      ArithmeticFunction.ofPowerSeries q (PA : PowerSeries ℤ) *
        ArithmeticFunction.ofPowerSeries q (PD : PowerSeries ℤ) := by
  intro PA PD PF
  rw [ArithmeticFunction.ofPowerSeries_pow q (by norm_num : (2 : ℕ) ≠ 0), ← map_mul]
  congr 1
  rw [← Polynomial.coe_mul]
  have hprod : PA * PD = 1 - C a_F * X ^ 2 + C ((q : ℤ) ^ 2) * X ^ 4 := by
    dsimp only [PA, PD]
    rw [ha]
    simp only [map_sub, map_pow, map_mul, map_ofNat]
    ring
  rw [hprod]
  ext k
  rw [PowerSeries.coeff_subst_X_pow (by norm_num : (2 : ℕ) ≠ 0), Polynomial.coeff_coe,
    Polynomial.coeff_coe]
  rcases k with _ | _ | _ | _ | _ | k
  · simp only [PF, dvd_zero, ↓reduceIte, Nat.zero_div, coeff_add, coeff_sub, coeff_one,
      coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  · simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X_pow]; norm_num
  · simp only [PF, dvd_refl, ↓reduceIte, Nat.div_self (by norm_num : 0 < 2), coeff_add, coeff_sub,
      coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  · simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X_pow]; norm_num
  · simp only [PF, coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  · have h4 : k + 5 ≠ 4 := by omega
    have h2 : k + 5 ≠ 2 := by omega
    have h0 : k + 5 ≠ 0 := by omega
    have hPF0 : ∀ m, 2 < m → PF.coeff m = 0 := by
      intro m hm
      dsimp only [PF]
      rw [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]
      have hm0 : m ≠ 0 := by omega
      have hm1 : m ≠ 1 := by omega
      have hm2 : m ≠ 2 := by omega
      simp [hm0, hm1, hm2]
    have hRHS0 : (1 - C a_F * X ^ 2 + C ((q : ℤ) ^ 2) * X ^ 4).coeff (k + 5) = 0 := by
      rw [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      simp [h2, h4]
    rw [hRHS0]
    split_ifs with hdvd
    · exact hPF0 _ (by omega)
    · rfl

/-- Over a field `κ`, if `d̄` is not a square then `X^2 - C d̄` is irreducible. -/
private lemma irreducible_X_sq_sub_C {κ : Type*} [Field κ] {dbar : κ} (hnsq : ¬ IsSquare dbar) :
    Irreducible (X ^ 2 - C dbar : κ[X]) := by
  have hdeg : (X ^ 2 - C dbar : κ[X]).natDegree = 2 := natDegree_X_pow_sub_C
  have hne0 : (X ^ 2 - C dbar : κ[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; norm_num at hdeg
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := by rintro rfl; simp at hpq; exact hne0 hpq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hpq; exact hne0 hpq
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_cases hp1 : p.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp1]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc ↦ hp0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp1, hc, map_zero])))
    · by_cases hq1 : q.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq1]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc ↦ hq0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hq1, hc, map_zero])))
      · exfalso
        have hpdeg : p.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (by
          rwa [Polynomial.degree_eq_natDegree hp0, Nat.cast_eq_one])
        have hfr : (X ^ 2 - C dbar : κ[X]).eval r = 0 := by
          rw [hpq, eval_mul, hr, zero_mul]
        simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hfr
        exact hnsq ⟨r, by rw [← sq, hfr]⟩

/-- Elementary splitting of a good prime `p` in `𝓞 F` given `τ ∈ 𝓞 F` with `τ ^ 2 = d'`
and `2 * d' * 𝓞 F ⊆ 𝓞 K + 𝓞 K * τ` (when `2 * d' ∉ p.asIdeal`). -/
private lemma quad_prime_splitting {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {d' : 𝓞 K} {τ : 𝓞 F} (hτ2 : τ ^ 2 = algebraMap (𝓞 K) (𝓞 F) d')
    (hli_K : ∀ u v : 𝓞 K, algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * τ = 0 →
      u = 0 ∧ v = 0)
    (h2d_mem : ∀ z : 𝓞 F, ∃ u v : 𝓞 K,
      (2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' * z =
        algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * τ)
    (p : HeightOneSpectrum (𝓞 K))
    (h2p : (2 : 𝓞 K) ∉ p.asIdeal) (hd'p : d' ∉ p.asIdeal) :
    let κp := 𝓞 K ⧸ p.asIdeal
    haveI : p.asIdeal.IsMaximal := p.isMaximal
    letI : Field κp := Ideal.Quotient.field p.asIdeal
    let dbar : κp := Ideal.Quotient.mk p.asIdeal d'
    (IsSquare dbar →
      ∃ P₁ P₂ : HeightOneSpectrum (𝓞 F), P₁ ≠ P₂ ∧
        (∀ P : HeightOneSpectrum (𝓞 F),
          P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal ↔ P = P₁ ∨ P = P₂) ∧
        (∃ e₁ : (𝓞 F ⧸ P₁.asIdeal) ≃+* κp,
          ∀ x : 𝓞 K, e₁ (Ideal.Quotient.mk P₁.asIdeal (algebraMap (𝓞 K) (𝓞 F) x)) =
            Ideal.Quotient.mk p.asIdeal x) ∧
        (∃ e₂ : (𝓞 F ⧸ P₂.asIdeal) ≃+* κp,
          ∀ x : 𝓞 K, e₂ (Ideal.Quotient.mk P₂.asIdeal (algebraMap (𝓞 K) (𝓞 F) x)) =
            Ideal.Quotient.mk p.asIdeal x)) ∧
    (¬ IsSquare dbar →
      ∃ (P₀ : HeightOneSpectrum (𝓞 F)),
        (∀ P : HeightOneSpectrum (𝓞 F),
          P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal ↔ P = P₀) ∧
        ∃ (κ' : Type) (_ : Field κ') (_ : Algebra κp κ') (_ : Fintype κ') (_ : DecidableEq κ')
          (tbar : κ'),
          Module.finrank κp κ' = 2 ∧ tbar ^ 2 = algebraMap κp κ' dbar ∧
          ∃ e₀ : (𝓞 F ⧸ P₀.asIdeal) ≃+* κ',
            ∀ x : 𝓞 K, e₀ (Ideal.Quotient.mk P₀.asIdeal (algebraMap (𝓞 K) (𝓞 F) x)) =
              algebraMap κp κ' (Ideal.Quotient.mk p.asIdeal x)) := by
  intro κp dbar
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  letI : Field κp := Ideal.Quotient.field p.asIdeal
  -- Uniqueness of `(u, v)` in `2 d' z = u + v τ`
  have huv_unique : ∀ {u₁ v₁ u₂ v₂ : 𝓞 K},
      algebraMap (𝓞 K) (𝓞 F) u₁ + algebraMap (𝓞 K) (𝓞 F) v₁ * τ =
        algebraMap (𝓞 K) (𝓞 F) u₂ + algebraMap (𝓞 K) (𝓞 F) v₂ * τ →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h
    have h0 : algebraMap (𝓞 K) (𝓞 F) (u₁ - u₂) + algebraMap (𝓞 K) (𝓞 F) (v₁ - v₂) * τ = 0 := by
      simp only [map_sub]; linear_combination h
    obtain ⟨hu, hv⟩ := hli_K (u₁ - u₂) (v₁ - v₂) h0
    exact ⟨sub_eq_zero.mp hu, sub_eq_zero.mp hv⟩
  choose uf vf hufvf using h2d_mem
  have hufvf_eq : ∀ z u v,
      (2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' * z =
        algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * τ →
      uf z = u ∧ vf z = v := fun z u v h ↦ huv_unique ((hufvf z).symm.trans h)
  have h2d_bar_ne : Ideal.Quotient.mk p.asIdeal (2 * d') ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    intro hmem
    rcases p.isPrime.mem_or_mem hmem with h2' | hd'
    · exact h2p h2'
    · exact hd'p hd'
  have h2_bar_ne : (2 : κp) ≠ 0 := by
    intro h0
    exact h2p (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_ofNat]; exact h0))
  have hd_bar_ne : dbar ≠ 0 := by
    intro h0; exact hd'p (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  -- Helper: given any field `L` with a ring hom `j : κp →+* L` and `w : L` with `w^2 = j dbar`,
  -- `z ↦ (j (2 dbar))⁻¹ * (j (uf z) + j (vf z) * w)` is a ring hom `𝓞 F →+* L`!
  have mkHom : ∀ {L : Type} [Field L] (j : κp →+* L) (w : L), w ^ 2 = j dbar →
      ∃ φ : 𝓞 F →+* L,
        (∀ z : 𝓞 F, φ z = (j (Ideal.Quotient.mk p.asIdeal (2 * d')))⁻¹ *
          (j (Ideal.Quotient.mk p.asIdeal (uf z)) + j (Ideal.Quotient.mk p.asIdeal (vf z)) * w)) ∧
        (∀ x : 𝓞 K, φ (algebraMap (𝓞 K) (𝓞 F) x) = j (Ideal.Quotient.mk p.asIdeal x)) ∧
        φ τ = w := by
    intro L _ j w hw
    have hj2d : j (Ideal.Quotient.mk p.asIdeal (2 * d')) ≠ 0 :=
      (map_ne_zero_iff j j.injective).mpr h2d_bar_ne
    let φ : 𝓞 F →+* L :=
      { toFun := fun z ↦ (j (Ideal.Quotient.mk p.asIdeal (2 * d')))⁻¹ *
          (j (Ideal.Quotient.mk p.asIdeal (uf z)) + j (Ideal.Quotient.mk p.asIdeal (vf z)) * w)
        map_one' := by
          have h1 := hufvf_eq 1 (2 * d') 0 (by simp [map_mul, map_ofNat])
          rw [h1.1, h1.2, map_zero, map_zero, zero_mul, add_zero, inv_mul_cancel₀ hj2d]
        map_zero' := by
          have h0 := hufvf_eq 0 0 0 (by simp)
          rw [h0.1, h0.2, map_zero, map_zero, zero_mul, add_zero, mul_zero]
        map_add' := fun z₁ z₂ ↦ by
          have hadd := hufvf_eq (z₁ + z₂) (uf z₁ + uf z₂) (vf z₁ + vf z₂) (by
            simp only [map_add]; linear_combination hufvf z₁ + hufvf z₂)
          rw [hadd.1, hadd.2]
          simp only [map_add]
          ring
        map_mul' := fun z₁ z₂ ↦ by
          have hmul_eq : (2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' *
              ((2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' * (z₁ * z₂)) =
              algebraMap (𝓞 K) (𝓞 F) (uf z₁ * uf z₂ + vf z₁ * vf z₂ * d') +
              algebraMap (𝓞 K) (𝓞 F) (uf z₁ * vf z₂ + vf z₁ * uf z₂) * τ := by
            have h12 : ((2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' * z₁) *
                ((2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' * z₂) =
                (algebraMap (𝓞 K) (𝓞 F) (uf z₁) + algebraMap (𝓞 K) (𝓞 F) (vf z₁) * τ) *
                (algebraMap (𝓞 K) (𝓞 F) (uf z₂) + algebraMap (𝓞 K) (𝓞 F) (vf z₂) * τ) := by
              rw [hufvf z₁, hufvf z₂]
            simp only [map_add, map_mul]
            linear_combination h12 +
              algebraMap (𝓞 K) (𝓞 F) (vf z₁) * algebraMap (𝓞 K) (𝓞 F) (vf z₂) * hτ2
          have hmul_eq' : (2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' *
              ((2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' * (z₁ * z₂)) =
              algebraMap (𝓞 K) (𝓞 F) (2 * d' * uf (z₁ * z₂)) +
              algebraMap (𝓞 K) (𝓞 F) (2 * d' * vf (z₁ * z₂)) * τ := by
            simp only [map_mul, map_ofNat]
            linear_combination (2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' * hufvf (z₁ * z₂)
          obtain ⟨hu_eq, hv_eq⟩ := huv_unique (hmul_eq'.symm.trans hmul_eq)
          have hu_L := congrArg (j.comp (Ideal.Quotient.mk p.asIdeal)) hu_eq
          have hv_L := congrArg (j.comp (Ideal.Quotient.mk p.asIdeal)) hv_eq
          simp only [RingHom.comp_apply, map_add, map_mul, map_ofNat] at hu_L hv_L
          have h2d_split : j (Ideal.Quotient.mk p.asIdeal (2 * d')) =
              2 * j (Ideal.Quotient.mk p.asIdeal d') := by simp [map_mul, map_ofNat]
          rw [h2d_split] at hj2d ⊢
          have hcomb : 2 * j (Ideal.Quotient.mk p.asIdeal d') *
              (j (Ideal.Quotient.mk p.asIdeal (uf (z₁ * z₂))) +
                j (Ideal.Quotient.mk p.asIdeal (vf (z₁ * z₂))) * w) =
              (j (Ideal.Quotient.mk p.asIdeal (uf z₁)) +
                j (Ideal.Quotient.mk p.asIdeal (vf z₁)) * w) *
              (j (Ideal.Quotient.mk p.asIdeal (uf z₂)) +
                j (Ideal.Quotient.mk p.asIdeal (vf z₂)) * w) := by
            linear_combination hu_L + w * hv_L -
              j (Ideal.Quotient.mk p.asIdeal (vf z₁)) * j (Ideal.Quotient.mk p.asIdeal (vf z₂)) * hw
          apply mul_left_cancel₀ (mul_ne_zero hj2d hj2d)
          have hinv : (2 * j (Ideal.Quotient.mk p.asIdeal d')) *
              (2 * j (Ideal.Quotient.mk p.asIdeal d'))⁻¹ = 1 := mul_inv_cancel₀ hj2d
          linear_combination hcomb +
            (2 * j (Ideal.Quotient.mk p.asIdeal d')) *
              (j (Ideal.Quotient.mk p.asIdeal (uf (z₁ * z₂))) +
                j (Ideal.Quotient.mk p.asIdeal (vf (z₁ * z₂))) * w) * hinv -
            (j (Ideal.Quotient.mk p.asIdeal (uf z₁)) + j (Ideal.Quotient.mk p.asIdeal (vf z₁)) * w) *
              (j (Ideal.Quotient.mk p.asIdeal (uf z₂)) + j (Ideal.Quotient.mk p.asIdeal (vf z₂)) * w) *
              ((2 * j (Ideal.Quotient.mk p.asIdeal d')) *
                (2 * j (Ideal.Quotient.mk p.asIdeal d'))⁻¹ + 1) * hinv }
    refine ⟨φ, fun _ ↦ rfl, ?_, ?_⟩
    · intro x
      have hx := hufvf_eq (algebraMap (𝓞 K) (𝓞 F) x) (2 * d' * x) 0 (by
        simp only [map_mul, map_ofNat, map_zero, zero_mul, add_zero])
      change (j (Ideal.Quotient.mk p.asIdeal (2 * d')))⁻¹ *
        (j (Ideal.Quotient.mk p.asIdeal (uf _)) + j (Ideal.Quotient.mk p.asIdeal (vf _)) * w) = _
      rw [hx.1, hx.2, map_zero, map_zero, zero_mul, add_zero,
        map_mul (Ideal.Quotient.mk p.asIdeal) (2 * d') x, map_mul j, inv_mul_cancel_left₀ hj2d]
    · have hτ := hufvf_eq τ 0 (2 * d') (by simp only [map_mul, map_ofNat, map_zero, zero_add])
      change (j (Ideal.Quotient.mk p.asIdeal (2 * d')))⁻¹ *
        (j (Ideal.Quotient.mk p.asIdeal (uf τ)) + j (Ideal.Quotient.mk p.asIdeal (vf τ)) * w) = w
      rw [hτ.1, hτ.2, map_zero, map_zero, zero_add, inv_mul_cancel_left₀ hj2d]
  -- Helper: `RingHom.ker φ` is a `HeightOneSpectrum (𝓞 F)` lying over `p` whenever `φ` is
  -- surjective onto a field and extends `j ∘ mk` (with `j : κp →+* L`).
  have kerSpec : ∀ {L : Type} [Field L] (j : κp →+* L) (φ : 𝓞 F →+* L)
      (hφ_K : ∀ x : 𝓞 K, φ (algebraMap (𝓞 K) (𝓞 F) x) = j (Ideal.Quotient.mk p.asIdeal x))
      (hsurj : Function.Surjective φ),
      ∃ P : HeightOneSpectrum (𝓞 F), P.asIdeal = RingHom.ker φ ∧
        P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal := by
    intro L _ j φ hφ_K hsurj
    have hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hsurj
    have hcomap : (RingHom.ker φ).comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal := by
      ext x
      simp only [Ideal.mem_comap, RingHom.mem_ker, hφ_K, map_eq_zero_iff j j.injective]
      exact Ideal.Quotient.eq_zero_iff_mem
    have hne : RingHom.ker φ ≠ ⊥ := by
      intro hbot
      obtain ⟨x, hx_mem, hx_ne⟩ : ∃ x ∈ p.asIdeal, x ≠ 0 := by
        by_contra hall; push Not at hall
        exact p.ne_bot (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx))
      have hmem : algebraMap (𝓞 K) (𝓞 F) x ∈ RingHom.ker φ := by
        rw [← Ideal.mem_comap, hcomap]; exact hx_mem
      rw [hbot, Ideal.mem_bot] at hmem
      exact hx_ne (hli_K x 0 (by simpa using hmem)).1
    exact ⟨⟨RingHom.ker φ, hmax.isPrime, hne⟩, rfl, hcomap⟩
  constructor
  · -- Split case: `IsSquare dbar`
    rintro ⟨rbar, hrbar⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
    have hr2 : (Ideal.Quotient.mk p.asIdeal r) ^ 2 = dbar := by rw [sq, ← hrbar]
    have hr_ne : Ideal.Quotient.mk p.asIdeal r ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hr2; exact hd_bar_ne hr2.symm
    obtain ⟨φ₁, hφ₁_def, hφ₁_K, hφ₁_τ⟩ := mkHom (RingHom.id κp) (Ideal.Quotient.mk p.asIdeal r) hr2
    obtain ⟨φ₂, hφ₂_def, hφ₂_K, hφ₂_τ⟩ := mkHom (RingHom.id κp) (-Ideal.Quotient.mk p.asIdeal r)
      (by rw [neg_sq]; exact hr2)
    have hsurj₁ : Function.Surjective φ₁ := fun y ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨algebraMap (𝓞 K) (𝓞 F) x, hφ₁_K x⟩
    have hsurj₂ : Function.Surjective φ₂ := fun y ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨algebraMap (𝓞 K) (𝓞 F) x, hφ₂_K x⟩
    obtain ⟨P₁, hP₁_ker, hP₁_comap⟩ := kerSpec (RingHom.id κp) φ₁ hφ₁_K hsurj₁
    obtain ⟨P₂, hP₂_ker, hP₂_comap⟩ := kerSpec (RingHom.id κp) φ₂ hφ₂_K hsurj₂
    have hPne : P₁ ≠ P₂ := by
      intro heq
      have hmem1 : τ - algebraMap (𝓞 K) (𝓞 F) r ∈ P₁.asIdeal := by
        rw [hP₁_ker, RingHom.mem_ker, map_sub, hφ₁_τ, hφ₁_K, RingHom.id_apply, sub_self]
      rw [heq, hP₂_ker, RingHom.mem_ker, map_sub, hφ₂_τ, hφ₂_K, RingHom.id_apply] at hmem1
      have h2r : (2 : κp) * Ideal.Quotient.mk p.asIdeal r = 0 := by linear_combination -hmem1
      exact mul_ne_zero h2_bar_ne hr_ne h2r
    refine ⟨P₁, P₂, hPne, ?_, ?_, ?_⟩
    · intro P
      constructor
      · intro hcomap
        have hprod : (τ - algebraMap (𝓞 K) (𝓞 F) r) * (τ + algebraMap (𝓞 K) (𝓞 F) r) ∈
            P.asIdeal := by
          have heq : (τ - algebraMap (𝓞 K) (𝓞 F) r) * (τ + algebraMap (𝓞 K) (𝓞 F) r) =
              algebraMap (𝓞 K) (𝓞 F) (d' - r ^ 2) := by
            rw [map_sub, map_pow, ← hτ2]; ring
          rw [heq, ← Ideal.mem_comap, hcomap, ← Ideal.Quotient.eq_zero_iff_mem,
            map_sub, map_pow, hr2, sub_self]
        have h2d_not_P : algebraMap (𝓞 K) (𝓞 F) (2 * d') ∉ P.asIdeal := by
          rw [← Ideal.mem_comap, hcomap, ← Ideal.Quotient.eq_zero_iff_mem]
          exact h2d_bar_ne
        rcases P.isPrime.mem_or_mem hprod with hminus | hplus
        · left
          have hle : P₁.asIdeal ≤ P.asIdeal := by
            intro z hz
            rw [hP₁_ker, RingHom.mem_ker, hφ₁_def, RingHom.id_apply, RingHom.id_apply,
              RingHom.id_apply, mul_eq_zero, inv_eq_zero] at hz
            have hlin : Ideal.Quotient.mk p.asIdeal (uf z + vf z * r) = 0 := by
              simpa [map_add, map_mul] using hz.resolve_left h2d_bar_ne
            have hmem_p : uf z + vf z * r ∈ p.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hlin
            have hmem_P : algebraMap (𝓞 K) (𝓞 F) (uf z + vf z * r) ∈ P.asIdeal := by
              rwa [← Ideal.mem_comap, hcomap]
            have h2dz : algebraMap (𝓞 K) (𝓞 F) (2 * d') * z ∈ P.asIdeal := by
              have hrewrite : algebraMap (𝓞 K) (𝓞 F) (2 * d') * z =
                  algebraMap (𝓞 K) (𝓞 F) (uf z + vf z * r) +
                    algebraMap (𝓞 K) (𝓞 F) (vf z) * (τ - algebraMap (𝓞 K) (𝓞 F) r) := by
                simp only [map_add, map_mul, map_ofNat]
                linear_combination hufvf z
              rw [hrewrite]
              exact P.asIdeal.add_mem hmem_P (Ideal.mul_mem_left _ _ hminus)
            exact (P.isPrime.mem_or_mem h2dz).resolve_left h2d_not_P
          exact HeightOneSpectrum.ext ((P₁.isMaximal.eq_of_le P.isPrime.ne_top hle).symm)
        · right
          have hle : P₂.asIdeal ≤ P.asIdeal := by
            intro z hz
            rw [hP₂_ker, RingHom.mem_ker, hφ₂_def, RingHom.id_apply, RingHom.id_apply,
              RingHom.id_apply, mul_eq_zero, inv_eq_zero] at hz
            have hlin : Ideal.Quotient.mk p.asIdeal (uf z - vf z * r) = 0 := by
              simpa [map_sub, map_mul, mul_neg, ← sub_eq_add_neg] using hz.resolve_left h2d_bar_ne
            have hmem_p : uf z - vf z * r ∈ p.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hlin
            have hmem_P : algebraMap (𝓞 K) (𝓞 F) (uf z - vf z * r) ∈ P.asIdeal := by
              rwa [← Ideal.mem_comap, hcomap]
            have h2dz : algebraMap (𝓞 K) (𝓞 F) (2 * d') * z ∈ P.asIdeal := by
              have hrewrite : algebraMap (𝓞 K) (𝓞 F) (2 * d') * z =
                  algebraMap (𝓞 K) (𝓞 F) (uf z - vf z * r) +
                    algebraMap (𝓞 K) (𝓞 F) (vf z) * (τ + algebraMap (𝓞 K) (𝓞 F) r) := by
                simp only [map_sub, map_mul, map_ofNat]
                linear_combination hufvf z
              rw [hrewrite]
              exact P.asIdeal.add_mem hmem_P (Ideal.mul_mem_left _ _ hplus)
            exact (P.isPrime.mem_or_mem h2dz).resolve_left h2d_not_P
          exact HeightOneSpectrum.ext ((P₂.isMaximal.eq_of_le P.isPrime.ne_top hle).symm)
      · rintro (rfl | rfl)
        · exact hP₁_comap
        · exact hP₂_comap
    · refine ⟨(Ideal.quotientEquivAlgOfEq ℤ hP₁_ker).toRingEquiv.trans
        (RingHom.quotientKerEquivOfSurjective hsurj₁), fun x ↦ ?_⟩
      exact hφ₁_K x
    · refine ⟨(Ideal.quotientEquivAlgOfEq ℤ hP₂_ker).toRingEquiv.trans
        (RingHom.quotientKerEquivOfSurjective hsurj₂), fun x ↦ ?_⟩
      exact hφ₂_K x
  · -- Inert case: `¬ IsSquare dbar`
    intro hnsq
    let f : κp[X] := X ^ 2 - C dbar
    have hirr : Irreducible f := irreducible_X_sq_sub_C hnsq
    haveI : Fact (Irreducible f) := ⟨hirr⟩
    have hf_ne : f ≠ 0 := hirr.ne_zero
    have hdeg_f : f.natDegree = 2 := natDegree_X_pow_sub_C
    let κ' := AdjoinRoot f
    let tbar : κ' := AdjoinRoot.root f
    have htbar2 : tbar ^ 2 = algebraMap κp κ' dbar := by
      have h0 : Polynomial.eval₂ (AdjoinRoot.of f) tbar f = 0 := AdjoinRoot.eval₂_root f
      simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0
      exact h0
    let pb := AdjoinRoot.powerBasis hf_ne
    have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, hdeg_f]
    have hfin_κ' : Module.finrank κp κ' = 2 := by
      rw [pb.finrank, hdim]
    have hfin_κp : Finite κp :=
      Submodule.finiteQuotientOfFreeOfRankEq (p.asIdeal.restrictScalars ℤ)
        (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) _ p.ne_bot)
    letI : Fintype κp := Fintype.ofFinite κp
    have hfin_κ'_type : Finite κ' :=
      Finite.of_equiv (Fin pb.dim → κp) pb.basis.equivFun.toEquiv.symm
    letI : Fintype κ' := Fintype.ofFinite κ'
    letI : DecidableEq κ' := Classical.decEq κ'
    obtain ⟨φ, hφ_def, hφ_K, hφ_τ⟩ := mkHom (algebraMap κp κ') tbar htbar2
    have hsurj : Function.Surjective φ := by
      intro z
      have hbasis_span : ∀ w : κ', ∃ u v : κp, w = algebraMap κp κ' u + algebraMap κp κ' v * tbar := by
        intro w
        let c := pb.basis.repr w
        refine ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩, ?_⟩
        have hsum := (pb.basis.sum_repr w).symm
        have hsum' : ∑ i : Fin 2, c ((Fin.castOrderIso hdim.symm) i) •
            pb.basis ((Fin.castOrderIso hdim.symm) i) =
            ∑ i : Fin pb.dim, c i • pb.basis i :=
          (Fin.castOrderIso hdim.symm).toEquiv.sum_comp (fun i ↦ c i • pb.basis i)
        rw [hsum, ← hsum', Fin.sum_univ_two]
        have h0 : pb.basis ((Fin.castOrderIso hdim.symm) 0) = 1 := by
          simp [PowerBasis.basis_eq_pow]
        have h1 : pb.basis ((Fin.castOrderIso hdim.symm) 1) = tbar := by
          simp [PowerBasis.basis_eq_pow, pb, tbar]
        rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one]
        rfl
      obtain ⟨u, v, rfl⟩ := hbasis_span z
      obtain ⟨u0, rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨v0, rfl⟩ := Ideal.Quotient.mk_surjective v
      refine ⟨algebraMap (𝓞 K) (𝓞 F) u0 + algebraMap (𝓞 K) (𝓞 F) v0 * τ, ?_⟩
      rw [map_add, map_mul, hφ_K, hφ_K, hφ_τ]
    obtain ⟨P₀, hP₀_ker, hP₀_comap⟩ := kerSpec (algebraMap κp κ') φ hφ_K hsurj
    refine ⟨P₀, ?_, κ', inferInstance, inferInstance, inferInstance, inferInstance, tbar,
      hfin_κ', htbar2, (Ideal.quotientEquivAlgOfEq ℤ hP₀_ker).toRingEquiv.trans
        (RingHom.quotientKerEquivOfSurjective hsurj), fun x ↦ hφ_K x⟩
    intro P
    constructor
    · intro hcomap
      have h2d_not_P : algebraMap (𝓞 K) (𝓞 F) (2 * d') ∉ P.asIdeal := by
        rw [← Ideal.mem_comap, hcomap, ← Ideal.Quotient.eq_zero_iff_mem]
        exact h2d_bar_ne
      have hle : P₀.asIdeal ≤ P.asIdeal := by
        intro z hz
        rw [hP₀_ker, RingHom.mem_ker, hφ_def, mul_eq_zero, inv_eq_zero] at hz
        have hj2d : algebraMap κp κ' (Ideal.Quotient.mk p.asIdeal (2 * d')) ≠ 0 :=
          (map_ne_zero_iff _ (RingHom.injective _)).mpr h2d_bar_ne
        have hlin : algebraMap κp κ' (Ideal.Quotient.mk p.asIdeal (uf z)) +
            algebraMap κp κ' (Ideal.Quotient.mk p.asIdeal (vf z)) * tbar = 0 :=
          hz.resolve_left hj2d
        -- Since `tbar ∉ κp`, both coefficients vanish!
        have hv0 : Ideal.Quotient.mk p.asIdeal (vf z) = 0 := by
          by_contra hvne
          have htbar_mem : tbar = algebraMap κp κ'
              (-(Ideal.Quotient.mk p.asIdeal (uf z)) / Ideal.Quotient.mk p.asIdeal (vf z)) := by
            have hvne' : algebraMap κp κ' (Ideal.Quotient.mk p.asIdeal (vf z)) ≠ 0 :=
              (map_ne_zero_iff _ (RingHom.injective _)).mpr hvne
            rw [map_div₀, map_neg, eq_div_iff hvne']
            linear_combination hlin
          have hsq : IsSquare dbar := by
            refine ⟨-(Ideal.Quotient.mk p.asIdeal (uf z)) / Ideal.Quotient.mk p.asIdeal (vf z), ?_⟩
            apply (algebraMap κp κ').injective
            rw [map_mul, ← sq, ← htbar_mem, htbar2]
          exact hnsq hsq
        have hu0 : Ideal.Quotient.mk p.asIdeal (uf z) = 0 := by
          rw [hv0, map_zero, zero_mul, add_zero] at hlin
          exact (map_eq_zero_iff _ (RingHom.injective _)).mp hlin
        have huf_P : algebraMap (𝓞 K) (𝓞 F) (uf z) ∈ P.asIdeal := by
          rw [← Ideal.mem_comap, hcomap]; exact Ideal.Quotient.eq_zero_iff_mem.mp hu0
        have hvf_P : algebraMap (𝓞 K) (𝓞 F) (vf z) ∈ P.asIdeal := by
          rw [← Ideal.mem_comap, hcomap]; exact Ideal.Quotient.eq_zero_iff_mem.mp hv0
        have h2dz : algebraMap (𝓞 K) (𝓞 F) (2 * d') * z ∈ P.asIdeal := by
          have hrw : algebraMap (𝓞 K) (𝓞 F) (2 * d') * z =
              algebraMap (𝓞 K) (𝓞 F) (uf z) + algebraMap (𝓞 K) (𝓞 F) (vf z) * τ := by
            simpa only [map_mul, map_ofNat] using hufvf z
          rw [hrw]
          exact P.asIdeal.add_mem huf_P (Ideal.mul_mem_right _ _ hvf_P)
        exact (P.isPrime.mem_or_mem h2dz).resolve_left h2d_not_P
      exact HeightOneSpectrum.ext ((P₀.isMaximal.eq_of_le P.isPrime.ne_top hle).symm)
    · rintro rfl; exact hP₀_comap

/-- Lifting an integral fraction `x = num / den` in a number field `M` to the completion integers
`v.adicCompletionIntegers M` when `den ∉ v.asIdeal`, together with its residue. -/
private lemma completion_lift_frac {M : Type} [Field M] [NumberField M]
    (v : HeightOneSpectrum (𝓞 M)) (x : M) (num den : 𝓞 M)
    (hfrac : algebraMap (𝓞 M) M den * x = algebraMap (𝓞 M) M num)
    (hden : den ∉ v.asIdeal) :
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 M ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    ∃ x_R : v.adicCompletionIntegers M,
      algebraMap (v.adicCompletionIntegers M) (v.adicCompletion M) x_R =
        algebraMap M (v.adicCompletion M) x ∧
      completionResidueEquiv M v
        (Ideal.Quotient.mk v.asIdeal num / Ideal.Quotient.mk v.asIdeal den) =
        IsLocalRing.residue (v.adicCompletionIntegers M) x_R := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 M ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let R := v.adicCompletionIntegers M
  let L := v.adicCompletion M
  have hden_bar : Ideal.Quotient.mk v.asIdeal den ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hden_res : IsLocalRing.residue R (algebraMap (𝓞 M) R den) ≠ 0 := by
    rw [← completionResidueEquiv_mk M v den]
    exact (map_ne_zero_iff _ (completionResidueEquiv M v).injective).mpr hden_bar
  have hden_unit : IsUnit (algebraMap (𝓞 M) R den) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    exact hden_res ((IsLocalRing.residue_eq_zero_iff _).mpr hmem)
  let u : Rˣ := hden_unit.unit
  have hu_val : (u : R) = algebraMap (𝓞 M) R den := hden_unit.unit_spec
  let x_R : R := algebraMap (𝓞 M) R num * (u⁻¹ : Rˣ)
  have hden_L_ne : algebraMap M L (algebraMap (𝓞 M) M den) ≠ 0 := by
    have hden0 : den ≠ 0 := fun h0 ↦ hden (h0 ▸ v.asIdeal.zero_mem)
    have hM0 : algebraMap (𝓞 M) M den ≠ 0 :=
      fun h0 ↦ hden0 (FaithfulSMul.algebraMap_injective (𝓞 M) M (by simpa using h0))
    exact (map_ne_zero_iff _ (algebraMap M L).injective).mpr hM0
  have hcoe_alg : ∀ y : 𝓞 M,
      algebraMap R L (algebraMap (𝓞 M) R y) = algebraMap M L (algebraMap (𝓞 M) M y) := by
    intro y
    change ((algebraMap (𝓞 M) (v.adicCompletionIntegers M) y : v.adicCompletionIntegers M) :
      v.adicCompletion M) = algebraMap M (v.adicCompletion M) (algebraMap (𝓞 M) M y)
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
    rfl
  have hx_L : algebraMap R L x_R = algebraMap M L x := by
    apply mul_left_cancel₀ hden_L_ne
    have h1 : algebraMap M L (algebraMap (𝓞 M) M den) * algebraMap R L x_R =
        algebraMap R L ((u : R) * x_R) := by
      rw [← hcoe_alg den, ← map_mul, hu_val]
    have hux : (u : R) * x_R = algebraMap (𝓞 M) R num := by
      dsimp only [x_R]
      rw [mul_comm (algebraMap (𝓞 M) R num), ← mul_assoc, u.mul_inv, one_mul]
    rw [h1, hux, hcoe_alg, ← map_mul, hfrac]
  have hx_res : completionResidueEquiv M v
      (Ideal.Quotient.mk v.asIdeal num / Ideal.Quotient.mk v.asIdeal den) =
      IsLocalRing.residue R x_R := by
    apply mul_right_cancel₀ hden_res
    rw [← completionResidueEquiv_mk M v den, ← map_mul, div_mul_cancel₀ _ hden_bar,
      completionResidueEquiv_mk M v num, completionResidueEquiv_mk M v den, ← map_mul]
    congr 1
    dsimp only [x_R]
    rw [← hu_val, mul_assoc, u.inv_mul, mul_one]
  exact ⟨x_R, hx_L, hx_res⟩

/-- At any good prime `p` of `K`, the product of the local Euler factors of `A⁄F` at the primes
lying over `p` equals the product of the local Euler factors of `A` and `D` at `p`. -/
private lemma local_euler_match_good {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {a b d : K} {a_num c_a b_num c_b d_num c_d Δ_num c_Δ : 𝓞 K}
    (ha_frac : algebraMap (𝓞 K) K c_a * a = algebraMap (𝓞 K) K a_num)
    (hb_frac : algebraMap (𝓞 K) K c_b * b = algebraMap (𝓞 K) K b_num)
    (hd_frac : algebraMap (𝓞 K) K c_d * d = algebraMap (𝓞 K) K d_num)
    (hΔ_frac : algebraMap (𝓞 K) K c_Δ *
      (({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b } : WeierstrassCurve K).Δ) =
        algebraMap (𝓞 K) K Δ_num)
    {τ : 𝓞 F} (hτ2 : τ ^ 2 = algebraMap (𝓞 K) (𝓞 F) (c_d * d_num))
    (hli_K : ∀ u v : 𝓞 K, algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * τ = 0 →
      u = 0 ∧ v = 0)
    (h2d_mem : ∀ z : 𝓞 F, ∃ u v : 𝓞 K,
      (2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) (c_d * d_num) * z =
        algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * τ)
    (p : HeightOneSpectrum (𝓞 K))
    (h2p : (2 : 𝓞 K) ∉ p.asIdeal) (h3p : (3 : 𝓞 K) ∉ p.asIdeal)
    (hcap : c_a ∉ p.asIdeal) (hcbp : c_b ∉ p.asIdeal)
    (hcdp : c_d ∉ p.asIdeal) (hdnump : d_num ∉ p.asIdeal)
    (hΔnump : Δ_num ∉ p.asIdeal) (hcΔp : c_Δ ∉ p.asIdeal) :
    let A_W : WeierstrassCurve K := ⟨0, 0, 0, a, b⟩
    let D_W : WeierstrassCurve K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
    let AF_W : WeierstrassCurve F := A_W.baseChange F
    ∃ (S_p : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ P : HeightOneSpectrum (𝓞 F),
        P ∈ S_p ↔ P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal) ∧
      (∏ P ∈ S_p, (AF_W.baseChange (P.adicCompletion F)).localEulerFactor
        (P.adicCompletionIntegers F)) =
      (A_W.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K) *
      (D_W.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K) := by
  intro A_W D_W AF_W
  have hd'p : c_d * d_num ∉ p.asIdeal := fun hmem ↦
    (p.isPrime.mem_or_mem hmem).elim hcdp hdnump
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  let κp := 𝓞 K ⧸ p.asIdeal
  let R_p := p.adicCompletionIntegers K
  let L_p := p.adicCompletion K
  let e_K : IsLocalRing.ResidueField R_p ≃+* κp := (completionResidueEquiv K p).symm
  have h2_κp : (2 : κp) ≠ 0 := by
    intro h0; exact h2p (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_ofNat]; exact h0))
  have h3_κp : (3 : κp) ≠ 0 := by
    intro h0; exact h3p (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_ofNat]; exact h0))
  have h2_Rp : (2 : IsLocalRing.ResidueField R_p) ≠ 0 := fun h0 ↦ h2_κp (by
    have h1 := congrArg e_K h0; rw [map_ofNat, map_zero] at h1; exact h1)
  have h3_Rp : (3 : IsLocalRing.ResidueField R_p) ≠ 0 := fun h0 ↦ h3_κp (by
    have h1 := congrArg e_K h0; rw [map_ofNat, map_zero] at h1; exact h1)
  -- Lift `a, b, d` to `R_p`
  obtain ⟨a_R, ha_L, ha_res⟩ := completion_lift_frac p a a_num c_a ha_frac hcap
  obtain ⟨b_R, hb_L, hb_res⟩ := completion_lift_frac p b b_num c_b hb_frac hcbp
  obtain ⟨d_R, hd_L, hd_res⟩ := completion_lift_frac p d d_num c_d hd_frac hcdp
  let a_bar : κp := Ideal.Quotient.mk p.asIdeal a_num / Ideal.Quotient.mk p.asIdeal c_a
  let b_bar : κp := Ideal.Quotient.mk p.asIdeal b_num / Ideal.Quotient.mk p.asIdeal c_b
  let d_bar_f : κp := Ideal.Quotient.mk p.asIdeal d_num / Ideal.Quotient.mk p.asIdeal c_d
  have ha_eK : e_K (IsLocalRing.residue R_p a_R) = a_bar := by
    rw [← ha_res]; exact (completionResidueEquiv K p).symm_apply_apply _
  have hb_eK : e_K (IsLocalRing.residue R_p b_R) = b_bar := by
    rw [← hb_res]; exact (completionResidueEquiv K p).symm_apply_apply _
  have hd_eK : e_K (IsLocalRing.residue R_p d_R) = d_bar_f := by
    rw [← hd_res]; exact (completionResidueEquiv K p).symm_apply_apply _
  have hcd_bar_ne : Ideal.Quotient.mk p.asIdeal c_d ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hdnum_bar_ne : Ideal.Quotient.mk p.asIdeal d_num ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hd_bar_f_ne : d_bar_f ≠ 0 := div_ne_zero hdnum_bar_ne hcd_bar_ne
  -- Unit discriminants for `A_int` and `D_int` over `R_p`
  let A_int : WeierstrassCurve R_p := ⟨0, 0, 0, a_R, b_R⟩
  let D_int : WeierstrassCurve R_p := ⟨0, 0, 0, d_R ^ 2 * a_R, d_R ^ 3 * b_R⟩
  have hA_bc : A_int.baseChange L_p = A_W.baseChange L_p := by
    ext <;> simp [A_int, A_W, R_p, L_p, WeierstrassCurve.baseChange, ha_L, hb_L]
  have hD_bc : D_int.baseChange L_p = D_W.baseChange L_p := by
    ext <;> simp [D_int, D_W, R_p, L_p, WeierstrassCurve.baseChange, map_mul, map_pow,
      ha_L, hb_L, hd_L]
  have hA_Δ_unit : IsUnit A_int.Δ := by
    obtain ⟨Δ_R, hΔ_L, hΔ_res⟩ := completion_lift_frac p A_W.Δ Δ_num c_Δ hΔ_frac hcΔp
    have hΔ_eq : A_int.Δ = Δ_R := FaithfulSMul.algebraMap_injective R_p L_p (by
      have h1 : algebraMap R_p L_p A_int.Δ = (A_int.baseChange L_p).Δ := by
        simp [WeierstrassCurve.baseChange]
      rw [h1, hA_bc, hΔ_L]
      simp [L_p, WeierstrassCurve.baseChange])
    rw [hΔ_eq, ← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h0 : IsLocalRing.residue R_p Δ_R = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    rw [← hΔ_res] at h0
    have hbar0 : Ideal.Quotient.mk p.asIdeal Δ_num / Ideal.Quotient.mk p.asIdeal c_Δ = 0 :=
      (map_eq_zero_iff _ (completionResidueEquiv K p).injective).mp h0
    have hnum0 : Ideal.Quotient.mk p.asIdeal Δ_num = 0 :=
      (div_eq_zero_iff.mp hbar0).resolve_right (by rw [Ideal.Quotient.eq_zero_iff_mem]; exact hcΔp)
    exact hΔnump (Ideal.Quotient.eq_zero_iff_mem.mp hnum0)
  have hd_R_unit : IsUnit d_R := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h0 : IsLocalRing.residue R_p d_R = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    have hbar0 := congrArg e_K h0
    rw [hd_eK, map_zero] at hbar0
    exact hd_bar_f_ne hbar0
  have hD_Δ_unit : IsUnit D_int.Δ := by
    have hΔD : D_int.Δ = d_R ^ 6 * A_int.Δ := by
      simp only [D_int, A_int, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔD]
    exact (hd_R_unit.pow 6).mul hA_Δ_unit
  -- Compute `localPolynomial` of `A` and `D` at `p` in terms of `κp`
  let q_p : ℕ := Nat.card κp
  have hqp_eq : Nat.card (IsLocalRing.ResidueField R_p) = q_p := Nat.card_congr e_K.toEquiv
  let N_A : ℕ := Nat.card (shortAff a_bar b_bar).Point
  let N_D : ℕ := Nat.card (shortAff (d_bar_f ^ 2 * a_bar) (d_bar_f ^ 3 * b_bar)).Point
  have hNA_eq : Nat.card (shortAff (IsLocalRing.residue R_p a_R)
      (IsLocalRing.residue R_p b_R)).Point = N_A := by
    have hmap := card_point_map_ringEquiv e_K (shortAff (IsLocalRing.residue R_p a_R)
      (IsLocalRing.residue R_p b_R))
    have hcurve : ((shortAff (IsLocalRing.residue R_p a_R)
        (IsLocalRing.residue R_p b_R)).map e_K.toRingHom).toAffine =
        shortAff a_bar b_bar := by
      ext <;> simp [shortAff, WeierstrassCurve.toAffine, ha_eK, hb_eK]
    rw [hcurve] at hmap
    exact hmap.symm
  have hND_eq : Nat.card (shortAff (IsLocalRing.residue R_p (d_R ^ 2 * a_R))
      (IsLocalRing.residue R_p (d_R ^ 3 * b_R))).Point = N_D := by
    have hmap := card_point_map_ringEquiv e_K (shortAff (IsLocalRing.residue R_p (d_R ^ 2 * a_R))
      (IsLocalRing.residue R_p (d_R ^ 3 * b_R)))
    have hcurve : ((shortAff (IsLocalRing.residue R_p (d_R ^ 2 * a_R))
        (IsLocalRing.residue R_p (d_R ^ 3 * b_R))).map e_K.toRingHom).toAffine =
        shortAff (d_bar_f ^ 2 * a_bar) (d_bar_f ^ 3 * b_bar) := by
      ext <;> simp [shortAff, WeierstrassCurve.toAffine, ha_eK, hb_eK, hd_eK]
    rw [hcurve] at hmap
    exact hmap.symm
  have hPA : (A_W.baseChange L_p).localPolynomial R_p =
      1 - C ((q_p : ℤ) + 1 - N_A) * X + C (q_p : ℤ) * X ^ 2 := by
    rw [← hA_bc, localPolynomial_short_good h2_Rp h3_Rp a_R b_R hA_Δ_unit, hqp_eq, hNA_eq]
  have hPD : (D_W.baseChange L_p).localPolynomial R_p =
      1 - C ((q_p : ℤ) + 1 - N_D) * X + C (q_p : ℤ) * X ^ 2 := by
    rw [← hD_bc, localPolynomial_short_good h2_Rp h3_Rp (d_R ^ 2 * a_R) (d_R ^ 3 * b_R) hD_Δ_unit,
      hqp_eq, hND_eq]
  -- Helper: compute `localPolynomial` of `AF_W` at any `P` over `p` with `e_P : (𝓞 F ⧸ P) ≃+* L`
  have hPF_at : ∀ (P : HeightOneSpectrum (𝓞 F))
      (hcomap : P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal)
      {L : Type} [Field L] (j : κp →+* L)
      (e_P : (𝓞 F ⧸ P.asIdeal) ≃+* L)
      (he_P : ∀ x : 𝓞 K, e_P (Ideal.Quotient.mk P.asIdeal (algebraMap (𝓞 K) (𝓞 F) x)) =
        j (Ideal.Quotient.mk p.asIdeal x)),
      Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers F)) = Nat.card L ∧
      (AF_W.baseChange (P.adicCompletion F)).localPolynomial (P.adicCompletionIntegers F) =
        1 - C ((Nat.card L : ℤ) + 1 - (Nat.card (shortAff (j a_bar) (j b_bar)).Point : ℤ)) * X +
          C (Nat.card L : ℤ) * X ^ 2 := by
    intro P hcomap L _ j e_P he_P
    let R_P := P.adicCompletionIntegers F
    let L_P := P.adicCompletion F
    let ψ : IsLocalRing.ResidueField R_P ≃+* L := (completionResidueEquiv F P).symm.trans e_P
    have hqP : Nat.card (IsLocalRing.ResidueField R_P) = Nat.card L := Nat.card_congr ψ.toEquiv
    have hnotP : ∀ x : 𝓞 K, x ∉ p.asIdeal → algebraMap (𝓞 K) (𝓞 F) x ∉ P.asIdeal := by
      intro x hx hmem; exact hx (by rw [← hcomap]; exact hmem)
    have h2_RP : (2 : IsLocalRing.ResidueField R_P) ≠ 0 := by
      intro h0
      have h1 := congrArg ψ h0
      rw [map_ofNat, map_zero] at h1
      have h2L : (2 : L) ≠ 0 := by
        simpa only [map_ofNat] using (map_ne_zero_iff j j.injective).mpr h2_κp
      exact h2L h1
    have h3_RP : (3 : IsLocalRing.ResidueField R_P) ≠ 0 := by
      intro h0
      have h1 := congrArg ψ h0
      rw [map_ofNat, map_zero] at h1
      have h3L : (3 : L) ≠ 0 := by
        simpa only [map_ofNat] using (map_ne_zero_iff j j.injective).mpr h3_κp
      exact h3L h1
    have hlift_F : ∀ (x : K) (num den : 𝓞 K),
        algebraMap (𝓞 K) K den * x = algebraMap (𝓞 K) K num → den ∉ p.asIdeal →
        algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) den) * algebraMap K F x =
          algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) num) := by
      intro x num den hfr _
      have hcomm : ∀ y : 𝓞 K, algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) y) =
          algebraMap K F (algebraMap (𝓞 K) K y) := fun y ↦ rfl
      rw [hcomm, hcomm, ← map_mul, hfr]
    obtain ⟨a_FP, ha_FP_L, ha_FP_res⟩ := completion_lift_frac P (algebraMap K F a)
      (algebraMap (𝓞 K) (𝓞 F) a_num) (algebraMap (𝓞 K) (𝓞 F) c_a)
      (hlift_F a a_num c_a ha_frac hcap) (hnotP c_a hcap)
    obtain ⟨b_FP, hb_FP_L, hb_FP_res⟩ := completion_lift_frac P (algebraMap K F b)
      (algebraMap (𝓞 K) (𝓞 F) b_num) (algebraMap (𝓞 K) (𝓞 F) c_b)
      (hlift_F b b_num c_b hb_frac hcbp) (hnotP c_b hcbp)
    let AF_int : WeierstrassCurve R_P := ⟨0, 0, 0, a_FP, b_FP⟩
    have hAF_bc : AF_int.baseChange L_P = AF_W.baseChange L_P := by
      ext <;> simp [AF_int, AF_W, A_W, R_P, L_P, WeierstrassCurve.baseChange, ha_FP_L, hb_FP_L]
    have hAF_Δ_unit : IsUnit AF_int.Δ := by
      have hΔ_F_frac : algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) c_Δ) * AF_W.Δ =
          algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) Δ_num) := by
        have hAFΔ : AF_W.Δ = algebraMap K F A_W.Δ := by simp [AF_W, WeierstrassCurve.baseChange]
        rw [hAFΔ]
        exact hlift_F A_W.Δ Δ_num c_Δ hΔ_frac hcΔp
      obtain ⟨Δ_FP, hΔ_FP_L, hΔ_FP_res⟩ := completion_lift_frac P AF_W.Δ
        (algebraMap (𝓞 K) (𝓞 F) Δ_num) (algebraMap (𝓞 K) (𝓞 F) c_Δ)
        hΔ_F_frac (hnotP c_Δ hcΔp)
      have hΔ_eq : AF_int.Δ = Δ_FP := FaithfulSMul.algebraMap_injective R_P L_P (by
        have h1 : algebraMap R_P L_P AF_int.Δ = (AF_int.baseChange L_P).Δ := by
          simp [WeierstrassCurve.baseChange]
        rw [h1, hAF_bc, hΔ_FP_L]
        simp [L_P, WeierstrassCurve.baseChange])
      rw [hΔ_eq, ← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h0 : IsLocalRing.residue R_P Δ_FP = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
      rw [← hΔ_FP_res] at h0
      have hbar0 := (map_eq_zero_iff _ (completionResidueEquiv F P).injective).mp h0
      haveI : P.asIdeal.IsMaximal := P.isMaximal
      letI : Field (𝓞 F ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
      have hnum0 : Ideal.Quotient.mk P.asIdeal (algebraMap (𝓞 K) (𝓞 F) Δ_num) = 0 :=
        (div_eq_zero_iff.mp hbar0).resolve_right (by
          rw [Ideal.Quotient.eq_zero_iff_mem]; exact hnotP c_Δ hcΔp)
      exact hnotP Δ_num hΔnump (Ideal.Quotient.eq_zero_iff_mem.mp hnum0)
    have ha_ψ : ψ (IsLocalRing.residue R_P a_FP) = j a_bar := by
      haveI : P.asIdeal.IsMaximal := P.isMaximal
      letI : Field (𝓞 F ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
      dsimp only [ψ]
      rw [RingEquiv.trans_apply, ← ha_FP_res, (completionResidueEquiv F P).symm_apply_apply,
        map_div₀, he_P a_num, he_P c_a, map_div₀]
    have hb_ψ : ψ (IsLocalRing.residue R_P b_FP) = j b_bar := by
      haveI : P.asIdeal.IsMaximal := P.isMaximal
      letI : Field (𝓞 F ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
      dsimp only [ψ]
      rw [RingEquiv.trans_apply, ← hb_FP_res, (completionResidueEquiv F P).symm_apply_apply,
        map_div₀, he_P b_num, he_P c_b, map_div₀]
    have hNP_eq : Nat.card (shortAff (IsLocalRing.residue R_P a_FP)
        (IsLocalRing.residue R_P b_FP)).Point =
        Nat.card (shortAff (j a_bar) (j b_bar)).Point := by
      have hmap := card_point_map_ringEquiv ψ (shortAff (IsLocalRing.residue R_P a_FP)
        (IsLocalRing.residue R_P b_FP))
      have hcurve : ((shortAff (IsLocalRing.residue R_P a_FP)
          (IsLocalRing.residue R_P b_FP)).map ψ.toRingHom).toAffine =
          shortAff (j a_bar) (j b_bar) := by
        ext <;> simp [shortAff, WeierstrassCurve.toAffine, ha_ψ, hb_ψ]
      rw [hcurve] at hmap
      exact hmap.symm
    refine ⟨hqP, ?_⟩
    rw [← hAF_bc, localPolynomial_short_good h2_RP h3_RP a_FP b_FP hAF_Δ_unit, hqP, hNP_eq]
  -- Helper: cancel invertible arithmetic function factors
  have inv_eq : ∀ {u x y : ArithmeticFunction ℤ}, u * x = 1 → u * y = 1 → x = y := by
    intro u x y hx hy
    calc x = 1 * x := (one_mul x).symm
      _ = (u * y) * x := by rw [hy]
      _ = y * (u * x) := by ring
      _ = y := by rw [hx, mul_one]
  -- Get inverse identities for `A` and `D` at `p`
  have hfin_Rp : Finite (IsLocalRing.ResidueField R_p) := completionResidueField_finite K p
  have hA_inv := (localPolynomial_finSuppPos_and_inv R_p (A_W.baseChange L_p) hfin_Rp).2.1
  have hD_inv := (localPolynomial_finSuppPos_and_inv R_p (D_W.baseChange L_p) hfin_Rp).2.1
  have hfin_κp : Finite κp := Finite.of_equiv _ e_K.toEquiv
  letI : Fintype κp := Fintype.ofFinite κp
  -- Ellipticity of `shortAff a_bar b_bar` and its twist over `κp`
  have hEll_bar : (shortAff a_bar b_bar).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ_res_ne : IsLocalRing.residue R_p A_int.Δ ≠ 0 := by
      intro h0
      exact (IsLocalRing.notMem_maximalIdeal.mpr hA_Δ_unit)
        ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    have hΔ_map : e_K (IsLocalRing.residue R_p A_int.Δ) = (shortAff a_bar b_bar).Δ := by
      simp only [A_int, shortAff, WeierstrassCurve.toAffine, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_zero, ha_eK, hb_eK]
    rw [← hΔ_map]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e_K e_K.injective).mpr hΔ_res_ne)
  have hEll_Dbar : (shortAff (d_bar_f ^ 2 * a_bar) (d_bar_f ^ 3 * b_bar)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ_eq : (shortAff (d_bar_f ^ 2 * a_bar) (d_bar_f ^ 3 * b_bar)).Δ =
        d_bar_f ^ 6 * (shortAff a_bar b_bar).Δ := by
      simp only [shortAff, WeierstrassCurve.toAffine, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ_eq]
    exact ((isUnit_iff_ne_zero.mpr hd_bar_f_ne).pow 6).mul
      ((shortAff a_bar b_bar).isElliptic_iff.mp hEll_bar)
  -- Invoke `quad_prime_splitting`!
  obtain ⟨hsplit_case, hinert_case⟩ := quad_prime_splitting hτ2 hli_K h2d_mem p h2p hd'p
  let dbar : κp := Ideal.Quotient.mk p.asIdeal (c_d * d_num)
  have hdbar_rel : d_bar_f = dbar / (Ideal.Quotient.mk p.asIdeal c_d) ^ 2 := by
    dsimp only [d_bar_f, dbar]
    rw [map_mul]
    field_simp [hcd_bar_ne]
  by_cases hsq : IsSquare dbar
  · -- Split case
    obtain ⟨P₁, P₂, hPne, hPiff, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := hsplit_case hsq
    have hsq_f : IsSquare d_bar_f := by
      rcases hsq with ⟨r, hr⟩
      refine ⟨r / Ideal.Quotient.mk p.asIdeal c_d, ?_⟩
      rw [hdbar_rel, hr]; ring
    have hND_eq_NA : N_D = N_A := (card_point_eq_of_isSquare hd_bar_f_ne hsq_f).symm
    have hP₁_comap : P₁.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal :=
      (hPiff P₁).mpr (Or.inl rfl)
    have hP₂_comap : P₂.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal :=
      (hPiff P₂).mpr (Or.inr rfl)
    obtain ⟨hq1, hpoly1⟩ := hPF_at P₁ hP₁_comap (RingHom.id κp) e₁ he₁
    obtain ⟨hq2, hpoly2⟩ := hPF_at P₂ hP₂_comap (RingHom.id κp) e₂ he₂
    have hP₁_inv := (localPolynomial_finSuppPos_and_inv (P₁.adicCompletionIntegers F)
      (AF_W.baseChange (P₁.adicCompletion F)) (completionResidueField_finite F P₁)).2.1
    have hP₂_inv := (localPolynomial_finSuppPos_and_inv (P₂.adicCompletionIntegers F)
      (AF_W.baseChange (P₂.adicCompletion F)) (completionResidueField_finite F P₂)).2.1
    have hE1 : (AF_W.baseChange (P₁.adicCompletion F)).localEulerFactor
        (P₁.adicCompletionIntegers F) =
        (A_W.baseChange L_p).localEulerFactor R_p := by
      apply inv_eq hP₁_inv
      rw [hq1, hpoly1]
      simp only [RingHom.id_apply]
      change ArithmeticFunction.ofPowerSeries q_p
        ((1 - C ((q_p : ℤ) + 1 - N_A) * X + C (q_p : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * _ = 1
      rw [← hPA, ← hqp_eq]
      exact hA_inv
    have hE2 : (AF_W.baseChange (P₂.adicCompletion F)).localEulerFactor
        (P₂.adicCompletionIntegers F) =
        (D_W.baseChange L_p).localEulerFactor R_p := by
      apply inv_eq hP₂_inv
      rw [hq2, hpoly2]
      simp only [RingHom.id_apply]
      change ArithmeticFunction.ofPowerSeries q_p
        ((1 - C ((q_p : ℤ) + 1 - N_A) * X + C (q_p : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * _ = 1
      rw [← hND_eq_NA, ← hPD, ← hqp_eq]
      exact hD_inv
    refine ⟨{P₁, P₂}, fun P ↦ by simp [hPiff], ?_⟩
    rw [Finset.prod_pair hPne, hE1, hE2]
  · -- Inert case
    obtain ⟨P₀, hPiff, κ', _, _, _, _, tbar, hfinrank, htbar2, e₀, he₀⟩ := hinert_case hsq
    have hnsq_f : ¬ IsSquare d_bar_f := by
      rintro ⟨r, hr⟩
      apply hsq
      refine ⟨r * Ideal.Quotient.mk p.asIdeal c_d, ?_⟩
      have h1 : dbar = d_bar_f * (Ideal.Quotient.mk p.asIdeal c_d) ^ 2 := by
        rw [hdbar_rel, div_mul_cancel₀ _ (pow_ne_zero 2 hcd_bar_ne)]
      rw [h1, hr]; ring
    have hP₀_comap : P₀.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal :=
      (hPiff P₀).mpr rfl
    obtain ⟨hq0, hpoly0⟩ := hPF_at P₀ hP₀_comap (algebraMap κp κ') e₀ he₀
    have hP₀_inv := (localPolynomial_finSuppPos_and_inv (P₀.adicCompletionIntegers F)
      (AF_W.baseChange (P₀.adicCompletion F)) (completionResidueField_finite F P₀)).2.1
    -- Cardinality `|κ'| = |κp|^2`
    have hcard_κ' : Nat.card κ' = q_p ^ 2 := by
      have hfin_mod : Module.Finite κp κ' := Module.finite_of_finrank_pos (by rw [hfinrank]; norm_num)
      have hb := Module.finBasisOfFinrankEq κp κ' hfinrank
      have heq := Nat.card_congr hb.equivFun.toEquiv
      simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at heq
      simpa only [q_p, Nat.card_eq_fintype_card] using heq
    -- Point counts: `N_A + N_D = 2 q_p + 2` and `N_{P₀} = N_A * N_D`
    have hsum_AD : N_A + N_D = 2 * q_p + 2 :=
      card_point_add_twist_of_not_isSquare h2_κp hd_bar_f_ne hnsq_f
    let tbar' : κ' := tbar / algebraMap κp κ' (Ideal.Quotient.mk p.asIdeal c_d)
    have htbar'2 : tbar' ^ 2 = algebraMap κp κ' d_bar_f := by
      dsimp only [tbar']
      rw [div_pow, htbar2, hdbar_rel, map_div₀, map_pow]
    have hN0_eq : Nat.card (shortAff (algebraMap κp κ' a_bar) (algebraMap κp κ' b_bar)).Point =
        N_A * N_D := by
      have h := card_quad_ext_eq_mul (a := a_bar) (b := b_bar) h2_κp hd_bar_f_ne hnsq_f tbar' htbar'2 hfinrank
      have hbc : (shortAff a_bar b_bar).baseChange κ' =
          shortAff (algebraMap κp κ' a_bar) (algebraMap κp κ' b_bar) := by
        ext <;> simp [shortAff, WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
          WeierstrassCurve.Affine.baseChange]
      rw [hbc] at h
      exact h
    -- Relate `a_A, a_D, a_F` and apply `inert_ofPowerSeries_poly_eq`
    let a_A : ℤ := (q_p : ℤ) + 1 - N_A
    let a_F : ℤ := ((q_p : ℤ) ^ 2) + 1 - (N_A * N_D : ℕ)
    have ha_D : (q_p : ℤ) + 1 - N_D = -a_A := by
      have hsumZ : (N_A : ℤ) + (N_D : ℤ) = 2 * (q_p : ℤ) + 2 := by exact_mod_cast hsum_AD
      dsimp only [a_A]; linarith
    have ha_F : a_F = a_A ^ 2 - 2 * (q_p : ℤ) := by
      have hsumZ : (N_A : ℤ) + (N_D : ℤ) = 2 * (q_p : ℤ) + 2 := by exact_mod_cast hsum_AD
      dsimp only [a_F, a_A]
      push_cast
      nlinarith
    have hpoly_match :
        ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField (P₀.adicCompletionIntegers F)))
          (((AF_W.baseChange (P₀.adicCompletion F)).localPolynomial (P₀.adicCompletionIntegers F) : ℤ[X]) :
            PowerSeries ℤ) =
        ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R_p))
          (((A_W.baseChange L_p).localPolynomial R_p : ℤ[X]) : PowerSeries ℤ) *
        ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R_p))
          (((D_W.baseChange L_p).localPolynomial R_p : ℤ[X]) : PowerSeries ℤ) := by
      rw [hq0, hcard_κ', hpoly0, hcard_κ', hN0_eq, hqp_eq, hPA, hPD, ha_D]
      have h1 : (1 - C (-a_A) * X + C (q_p : ℤ) * X ^ 2 : ℤ[X]) =
          1 + C a_A * X + C (q_p : ℤ) * X ^ 2 := by
        simp only [map_neg, neg_mul, sub_neg_eq_add]
      rw [h1]
      have h2 : (1 - C ((q_p ^ 2 : ℕ) + 1 - (N_A * N_D : ℕ) : ℤ) * X +
          C ((q_p ^ 2 : ℕ) : ℤ) * X ^ 2 : ℤ[X]) =
          1 - C a_F * X + C ((q_p : ℤ) ^ 2) * X ^ 2 := by
        dsimp only [a_F]; push_cast; rfl
      rw [h2]
      exact inert_ofPowerSeries_poly_eq ha_F
    have hprod_inv :
        ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField (P₀.adicCompletionIntegers F)))
          (((AF_W.baseChange (P₀.adicCompletion F)).localPolynomial (P₀.adicCompletionIntegers F) : ℤ[X]) :
            PowerSeries ℤ) *
        ((A_W.baseChange L_p).localEulerFactor R_p * (D_W.baseChange L_p).localEulerFactor R_p) = 1 := by
      rw [hpoly_match]
      set pA := ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R_p))
        (((A_W.baseChange L_p).localPolynomial R_p : ℤ[X]) : PowerSeries ℤ)
      set pD := ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R_p))
        (((D_W.baseChange L_p).localPolynomial R_p : ℤ[X]) : PowerSeries ℤ)
      calc (pA * pD) *
            ((A_W.baseChange L_p).localEulerFactor R_p * (D_W.baseChange L_p).localEulerFactor R_p)
          = (pA * (A_W.baseChange L_p).localEulerFactor R_p) *
            (pD * (D_W.baseChange L_p).localEulerFactor R_p) := by ring
        _ = 1 * 1 := by rw [hA_inv, hD_inv]
        _ = 1 := one_mul 1
    refine ⟨{P₀}, fun P ↦ by simp [hPiff], ?_⟩
    rw [Finset.prod_singleton]
    exact inv_eq hP₀_inv hprod_inv

/-- For any nonzero element `x` of the ring of integers `𝓞 M`, only finitely many height-one
primes of `𝓞 M` contain `x`. -/
private lemma finite_heightOneSpectrum_mem {M : Type} [Field M] [NumberField M]
    {x : 𝓞 M} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 M) | x ∈ v.asIdeal}.Finite := by
  have hI : Ideal.span ({x} : Set (𝓞 M)) ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hsub : HeightOneSpectrum.asIdeal '' {v : HeightOneSpectrum (𝓞 M) | x ∈ v.asIdeal} ⊆
      ↑(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({x} : Set (𝓞 M)))).toFinset := by
    rintro _ ⟨v, hv, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hI]
    exact ⟨v.isPrime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv)⟩
  exact Set.Finite.of_finite_image
    ((Finset.finite_toSet _).subset hsub)
    (fun v₁ _ v₂ _ h ↦ HeightOneSpectrum.ext h)

end GlobalFactorization

end ArtinQuadFactorization

open scoped WeierstrassCurve.Affine BigOperators Classical
open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open ArtinQuadFactorization

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R1.H1 := by
  intro K F _ _ _ _ _ _ _ _ _ _ a b d t hfinrank hnsq ht0 ht2 A D hAell hDell
  -- Step 1: Clear denominators for `a, b, d, A.Δ` in `𝓞 K`.
  obtain ⟨⟨a_num, c_a⟩, ha_frac⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) a
  obtain ⟨⟨b_num, c_b⟩, hb_frac⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) b
  obtain ⟨⟨d_num, c_d⟩, hd_frac⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) d
  let A_W : WeierstrassCurve K := ⟨0, 0, 0, a, b⟩
  let D_W : WeierstrassCurve K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
  let AF_W : WeierstrassCurve F := A_W.baseChange F
  obtain ⟨⟨Δ_num, c_Δ⟩, hΔ_frac⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) A_W.Δ
  have hc_a_ne : (c_a : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero c_a.2
  have hc_b_ne : (c_b : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero c_b.2
  have hc_d_ne : (c_d : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero c_d.2
  have hc_Δ_ne : (c_Δ : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero c_Δ.2
  have ha_fr : algebraMap (𝓞 K) K c_a * a = algebraMap (𝓞 K) K a_num := by
    simpa [mul_comm] using ha_frac
  have hb_fr : algebraMap (𝓞 K) K c_b * b = algebraMap (𝓞 K) K b_num := by
    simpa [mul_comm] using hb_frac
  have hd_fr : algebraMap (𝓞 K) K c_d * d = algebraMap (𝓞 K) K d_num := by
    simpa [mul_comm] using hd_frac
  have hΔ_fr : algebraMap (𝓞 K) K c_Δ * A_W.Δ = algebraMap (𝓞 K) K Δ_num := by
    simpa [mul_comm] using hΔ_frac
  have hd_ne : d ≠ 0 := by
    intro h0; exact hnsq ⟨0, by rw [h0, mul_zero]⟩
  have hd_num_ne : d_num ≠ 0 := by
    intro h0
    have hcdK : algebraMap (𝓞 K) K c_d ≠ 0 :=
      fun h ↦ hc_d_ne (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h))
    rw [h0, map_zero] at hd_fr
    exact mul_ne_zero hcdK hd_ne hd_fr
  have hΔ_ne : A_W.Δ ≠ 0 := by
    have hu : IsUnit A.Δ := A.isElliptic_iff.mp hAell
    exact hu.ne_zero
  have hΔ_num_ne : Δ_num ≠ 0 := by
    intro h0
    have hcΔK : algebraMap (𝓞 K) K c_Δ ≠ 0 :=
      fun h ↦ hc_Δ_ne (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h))
    rw [h0, map_zero] at hΔ_fr
    exact mul_ne_zero hcΔK hΔ_ne hΔ_fr
  -- Step 2: Construct `τ = c_d * t ∈ 𝓞 F` with `τ ^ 2 = d' := c_d * d_num`,
  -- prove `{1, t}` is a `K`-basis of `F`, build `σ_F : F ≃+* F` with `σ_F t = -t`,
  -- and deduce `hli_K` and `h2d_mem`.
  let d' : 𝓞 K := (c_d : 𝓞 K) * d_num
  have hd'_ne : d' ≠ 0 := mul_ne_zero hc_d_ne hd_num_ne
  have hτ_val_sq : (algebraMap (𝓞 K) F c_d * t) ^ 2 = algebraMap (𝓞 K) F d' := by
    have hcd_eq : algebraMap (𝓞 K) F c_d = algebraMap K F (algebraMap (𝓞 K) K c_d) := rfl
    have hd'_eq : algebraMap (𝓞 K) F d' =
        algebraMap K F (algebraMap (𝓞 K) K c_d * algebraMap (𝓞 K) K d_num) := by
      simp [d', IsScalarTower.algebraMap_apply (𝓞 K) K F]
    rw [mul_pow, ht2, hcd_eq, hd'_eq, ← map_pow, ← map_mul]
    congr 1
    calc algebraMap (𝓞 K) K c_d ^ 2 * d
        = algebraMap (𝓞 K) K c_d * (algebraMap (𝓞 K) K c_d * d) := by ring
      _ = algebraMap (𝓞 K) K c_d * algebraMap (𝓞 K) K d_num := by rw [hd_fr]
  have hτ_int : _root_.IsIntegral ℤ (algebraMap (𝓞 K) F c_d * t) := by
    have hd'_int : _root_.IsIntegral ℤ (algebraMap (𝓞 K) F d') :=
      (NumberField.RingOfIntegers.isIntegral_coe d').map (IsScalarTower.toAlgHom ℤ K F)
    obtain ⟨p, hp_monic, hp_eval⟩ := hd'_int
    refine ⟨p.comp (Polynomial.X ^ 2), hp_monic.comp (Polynomial.monic_X_pow 2) (by norm_num), ?_⟩
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, hτ_val_sq, hp_eval]
  let τ : 𝓞 F := ⟨algebraMap (𝓞 K) F c_d * t, hτ_int⟩
  have hτ2 : τ ^ 2 = algebraMap (𝓞 K) (𝓞 F) d' := by
    apply Subtype.ext
    change (algebraMap (𝓞 F) F) (τ ^ 2) = (algebraMap (𝓞 F) F) (algebraMap (𝓞 K) (𝓞 F) d')
    rw [map_pow]
    exact hτ_val_sq
  have hli_F : ∀ u v : K, algebraMap K F u + algebraMap K F v * t = 0 → u = 0 ∧ v = 0 := by
    intro u v huv
    by_cases hv : v = 0
    · rw [hv, map_zero, zero_mul, add_zero] at huv
      exact ⟨(map_eq_zero_iff _ (algebraMap K F).injective).mp huv, hv⟩
    · exfalso
      have ht_eq : t = algebraMap K F (-u / v) := by
        have hvF : algebraMap K F v ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr hv
        rw [map_div₀, map_neg, eq_div_iff hvF]
        linear_combination huv
      have hsq_d : IsSquare d := by
        refine ⟨-u / v, ?_⟩
        apply (algebraMap K F).injective
        rw [map_mul, ← sq, ← ht_eq, ht2]
      exact hnsq hsq_d
  have hli_K : ∀ u v : 𝓞 K, algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * τ = 0 →
      u = 0 ∧ v = 0 := by
    intro u v huv
    have hval := congrArg (algebraMap (𝓞 F) F) huv
    rw [map_add, map_mul, map_zero] at hval
    have hval' : algebraMap K F (algebraMap (𝓞 K) K u) +
        algebraMap K F (algebraMap (𝓞 K) K v * algebraMap (𝓞 K) K c_d) * t = 0 := by
      have h1 : algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) u) =
          algebraMap K F (algebraMap (𝓞 K) K u) := rfl
      have h2 : algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) v) =
          algebraMap K F (algebraMap (𝓞 K) K v) := rfl
      have h3 : algebraMap (𝓞 F) F τ = algebraMap K F (algebraMap (𝓞 K) K c_d) * t := rfl
      rw [h1, h2, h3] at hval
      rw [map_mul]
      linear_combination hval
    obtain ⟨huK, hvcK⟩ := hli_F _ _ hval'
    have hu0 : u = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using huK)
    have hcdK : algebraMap (𝓞 K) K c_d ≠ 0 :=
      fun h ↦ hc_d_ne (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h))
    have hvK : algebraMap (𝓞 K) K v = 0 := (mul_eq_zero.mp hvcK).resolve_right hcdK
    exact ⟨hu0, FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using hvK)⟩
  have hspan_F : ∀ x : F, ∃ u v : K, x = algebraMap K F u + algebraMap K F v * t := by
    let Φ : (Fin 2 → K) →ₗ[K] F :=
      { toFun := fun c ↦ c 0 • (1 : F) + c 1 • t
        map_add' := fun c₁ c₂ ↦ by simp [add_smul]; abel
        map_smul' := fun r c ↦ by simp [smul_add, mul_smul] }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hc' : algebraMap K F (c 0) + algebraMap K F (c 1) * t = 0 := by
        simpa [Φ, Algebra.smul_def] using hc
      obtain ⟨h0, h1⟩ := hli_F (c 0) (c 1) hc'
      ext i; fin_cases i <;> assumption
    have hΦ_surj : Function.Surjective Φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Module.finrank_fin_fun, hfinrank])).mp hΦ_inj
    intro x
    obtain ⟨c, rfl⟩ := hΦ_surj x
    exact ⟨c 0, c 1, by simp [Φ, Algebra.smul_def]⟩
  choose uF vF huFvF using hspan_F
  have huv_F_eq : ∀ x u v, x = algebraMap K F u + algebraMap K F v * t →
      uF x = u ∧ vF x = v := by
    intro x u v h
    have h0 : algebraMap K F (uF x - u) + algebraMap K F (vF x - v) * t = 0 := by
      simp only [map_sub]; linear_combination (huFvF x).symm.trans h
    obtain ⟨hu, hv⟩ := hli_F _ _ h0
    exact ⟨sub_eq_zero.mp hu, sub_eq_zero.mp hv⟩
  let σ_F : F →+* F :=
    { toFun := fun x ↦ algebraMap K F (uF x) - algebraMap K F (vF x) * t
      map_one' := by
        have h1 := huv_F_eq 1 1 0 (by simp)
        rw [h1.1, h1.2, map_one, map_zero, zero_mul, sub_zero]
      map_zero' := by
        have h0 := huv_F_eq 0 0 0 (by simp)
        rw [h0.1, h0.2, map_zero, zero_mul, sub_zero]
      map_add' := fun x y ↦ by
        have hxy := huv_F_eq (x + y) (uF x + uF y) (vF x + vF y) (by
          simp only [map_add]; linear_combination huFvF x + huFvF y)
        rw [hxy.1, hxy.2, map_add, map_add]; ring
      map_mul' := fun x y ↦ by
        have hxy := huv_F_eq (x * y) (uF x * uF y + vF x * vF y * d)
            (uF x * vF y + vF x * uF y) (by
          have hm : x * y = (algebraMap K F (uF x) + algebraMap K F (vF x) * t) *
              (algebraMap K F (uF y) + algebraMap K F (vF y) * t) := by
            rw [← huFvF x, ← huFvF y]
          simp only [map_add, map_mul]
          linear_combination hm + algebraMap K F (vF x) * algebraMap K F (vF y) * ht2)
        rw [hxy.1, hxy.2]
        simp only [map_add, map_mul]
        linear_combination -(algebraMap K F (vF x) * algebraMap K F (vF y) * ht2) }
  have h2d_mem : ∀ z : 𝓞 F, ∃ u v : 𝓞 K,
      (2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' * z =
        algebraMap (𝓞 K) (𝓞 F) u + algebraMap (𝓞 K) (𝓞 F) v * τ := by
    intro z
    have hz_int : _root_.IsIntegral ℤ (z : F) := NumberField.RingOfIntegers.isIntegral_coe z
    have hσz_int : _root_.IsIntegral ℤ (σ_F (z : F)) := by
      obtain ⟨p, hp_monic, hp_eval⟩ := hz_int
      refine ⟨p, hp_monic, ?_⟩
      have hcomm : σ_F.comp (algebraMap ℤ F) = algebraMap ℤ F := by
        ext; simp
      have h1 := congrArg σ_F hp_eval
      rw [map_zero, Polynomial.hom_eval₂, hcomm] at h1
      exact h1
    have h2u_int : _root_.IsIntegral ℤ (2 * uF (z : F)) := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K F) (algebraMap K F).injective]
      have hsum : (IsScalarTower.toAlgHom ℤ K F) (2 * uF (z : F)) = (z : F) + σ_F (z : F) := by
        change algebraMap K F (2 * uF (z : F)) =
          (z : F) + (algebraMap K F (uF (z : F)) - algebraMap K F (vF (z : F)) * t)
        rw [map_mul, map_ofNat]
        linear_combination -(huFvF (z : F))
      rw [hsum]
      exact hz_int.add hσz_int
    have h2dv_int : _root_.IsIntegral ℤ (2 * algebraMap (𝓞 K) K d_num * vF (z : F)) := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K F) (algebraMap K F).injective]
      have hdiff : (IsScalarTower.toAlgHom ℤ K F) (2 * algebraMap (𝓞 K) K d_num * vF (z : F)) =
          ((z : F) - σ_F (z : F)) * (τ : F) := by
        change algebraMap K F (2 * algebraMap (𝓞 K) K d_num * vF (z : F)) =
          ((z : F) - (algebraMap K F (uF (z : F)) - algebraMap K F (vF (z : F)) * t)) *
            (algebraMap K F (algebraMap (𝓞 K) K c_d) * t)
        have h1 : (z : F) - (algebraMap K F (uF (z : F)) - algebraMap K F (vF (z : F)) * t) =
            2 * algebraMap K F (vF (z : F)) * t := by
          linear_combination huFvF (z : F)
        rw [h1]
        have h2 : (2 * algebraMap K F (vF (z : F)) * t) *
            (algebraMap K F (algebraMap (𝓞 K) K c_d) * t) =
            2 * algebraMap K F (vF (z : F)) * algebraMap K F (algebraMap (𝓞 K) K c_d) * t ^ 2 := by
          ring
        rw [h2, ht2, mul_assoc (2 * algebraMap K F (vF (z : F))), ← map_mul (algebraMap K F), hd_fr]
        simp only [map_mul, map_ofNat]; ring
      rw [hdiff]
      exact (hz_int.sub hσz_int).mul hτ_int
    let u_int : 𝓞 K := ⟨algebraMap (𝓞 K) K d' * (2 * uF (z : F)),
      (NumberField.RingOfIntegers.isIntegral_coe d').mul h2u_int⟩
    let v_int : 𝓞 K := ⟨2 * algebraMap (𝓞 K) K d_num * vF (z : F), h2dv_int⟩
    refine ⟨u_int, v_int, ?_⟩
    apply FaithfulSMul.algebraMap_injective (𝓞 F) F
    rw [map_mul (algebraMap (𝓞 F) F) ((2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d') z,
      map_mul (algebraMap (𝓞 F) F) 2 (algebraMap (𝓞 K) (𝓞 F) d'), map_ofNat,
      map_add (algebraMap (𝓞 F) F), map_mul (algebraMap (𝓞 F) F) (algebraMap (𝓞 K) (𝓞 F) v_int) τ]
    have h1 : algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) d') =
        algebraMap K F (algebraMap (𝓞 K) K d') := rfl
    have h2 : algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) u_int) =
        algebraMap K F (algebraMap (𝓞 K) K d' * (2 * uF (z : F))) := rfl
    have h3 : algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) v_int) =
        algebraMap K F (2 * algebraMap (𝓞 K) K d_num * vF (z : F)) := rfl
    have h4 : algebraMap (𝓞 F) F τ = algebraMap K F (algebraMap (𝓞 K) K c_d) * t := rfl
    have h5 : algebraMap (𝓞 F) F z = (z : F) := rfl
    rw [h1, h2, h3, h4, h5]
    have hd'_K : algebraMap (𝓞 K) K d' = algebraMap (𝓞 K) K c_d * algebraMap (𝓞 K) K d_num := by
      simp [d']
    rw [hd'_K]
    simp only [map_mul, map_ofNat]
    linear_combination (2 : F) * algebraMap K F (algebraMap (𝓞 K) K c_d) *
      algebraMap K F (algebraMap (𝓞 K) K d_num) * huFvF (z : F)
  -- Step 3: Define `under_prime`, `primesOver`, bad prime sets `B_K`, `B_F`.
  have hunder_ne_bot : ∀ P : HeightOneSpectrum (𝓞 F),
      P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) ≠ ⊥ := by
    intro P hbot
    obtain ⟨z, hz_mem, hz_ne⟩ : ∃ z ∈ P.asIdeal, z ≠ 0 := by
      by_contra hall; push Not at hall
      exact P.ne_bot (eq_bot_iff.mpr fun z hz ↦ Ideal.mem_bot.mpr (hall z hz))
    obtain ⟨u, v, huv⟩ := h2d_mem z
    have hnorm_mem : u ^ 2 - v ^ 2 * d' ∈ P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) := by
      rw [Ideal.mem_comap, map_sub, map_pow, map_mul, map_pow, ← hτ2]
      have hfac : algebraMap (𝓞 K) (𝓞 F) u ^ 2 - algebraMap (𝓞 K) (𝓞 F) v ^ 2 * τ ^ 2 =
          ((2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' * z) *
            (algebraMap (𝓞 K) (𝓞 F) u - algebraMap (𝓞 K) (𝓞 F) v * τ) := by
        rw [huv]; ring
      rw [hfac]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hz_mem)
    rw [hbot, Ideal.mem_bot] at hnorm_mem
    by_cases hv : v = 0
    · rw [hv, zero_pow (by norm_num), zero_mul, sub_zero] at hnorm_mem
      have hu : u = 0 := eq_zero_of_pow_eq_zero hnorm_mem
      rw [hu, hv, map_zero, zero_mul, add_zero] at huv
      have h2dF : (2 : 𝓞 F) * algebraMap (𝓞 K) (𝓞 F) d' ≠ 0 := by
        refine mul_ne_zero (by norm_num) ?_
        intro h0; exact hd'_ne (hli_K d' 0 (by simpa using h0)).1
      exact mul_ne_zero h2dF hz_ne huv
    · exfalso
      have hvK : algebraMap (𝓞 K) K v ≠ 0 :=
        fun h ↦ hv (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h))
      have hcdK : algebraMap (𝓞 K) K c_d ≠ 0 :=
        fun h ↦ hc_d_ne (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h))
      have hK_eq : algebraMap (𝓞 K) K u ^ 2 = algebraMap (𝓞 K) K v ^ 2 * algebraMap (𝓞 K) K d' := by
        have h := congrArg (algebraMap (𝓞 K) K) hnorm_mem
        simp only [map_sub, map_pow, map_mul, map_zero, sub_eq_zero] at h
        exact h
      have hd'_K : algebraMap (𝓞 K) K d' = algebraMap (𝓞 K) K c_d ^ 2 * d := by
        dsimp only [d']; rw [map_mul, ← hd_fr]; ring
      rw [hd'_K] at hK_eq
      apply hnsq
      refine ⟨algebraMap (𝓞 K) K u / (algebraMap (𝓞 K) K v * algebraMap (𝓞 K) K c_d), ?_⟩
      rw [← sq, div_pow, mul_pow, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hvK) (pow_ne_zero 2 hcdK))]
      linear_combination -hK_eq
  let under_prime : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 K) := fun P ↦
    ⟨P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)), P.isPrime.comap _, hunder_ne_bot P⟩
  have hprimesOver_fin : ∀ p : HeightOneSpectrum (𝓞 K),
      {P : HeightOneSpectrum (𝓞 F) | under_prime P = p}.Finite := by
    intro p
    obtain ⟨x, hx_mem, hx_ne⟩ : ∃ x ∈ p.asIdeal, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact p.ne_bot (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx))
    have hxF_ne : algebraMap (𝓞 K) (𝓞 F) x ≠ 0 :=
      fun h ↦ hx_ne (hli_K x 0 (by simpa using h)).1
    refine (finite_heightOneSpectrum_mem hxF_ne).subset fun P hP ↦ ?_
    have hcomap : P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal :=
      congrArg HeightOneSpectrum.asIdeal hP
    rw [Set.mem_ofPred_eq, ← Ideal.mem_comap, hcomap]
    exact hx_mem
  let primesOver : HeightOneSpectrum (𝓞 K) → Finset (HeightOneSpectrum (𝓞 F)) :=
    fun p ↦ (hprimesOver_fin p).toFinset
  have hmem_primesOver : ∀ (p : HeightOneSpectrum (𝓞 K)) (P : HeightOneSpectrum (𝓞 F)),
      P ∈ primesOver p ↔ under_prime P = p := fun p P ↦ by
    simp [primesOver]
  have hmem_primesOver_comap : ∀ (p : HeightOneSpectrum (𝓞 K)) (P : HeightOneSpectrum (𝓞 F)),
      P ∈ primesOver p ↔ P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F)) = p.asIdeal := by
    intro p P
    rw [hmem_primesOver]
    exact ⟨fun h ↦ congrArg HeightOneSpectrum.asIdeal h, fun h ↦ HeightOneSpectrum.ext h⟩
  let badElem : 𝓞 K := 6 * c_a * c_b * c_d * d_num * Δ_num * c_Δ
  have hbad_ne : badElem ≠ 0 := by
    dsimp only [badElem]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hc_a_ne) hc_b_ne) hc_d_ne) hd_num_ne) hΔ_num_ne) hc_Δ_ne
  have hbadF_ne : algebraMap (𝓞 K) (𝓞 F) badElem ≠ 0 :=
    fun h ↦ hbad_ne (hli_K badElem 0 (by simpa using h)).1
  let B_K : Finset (HeightOneSpectrum (𝓞 K)) := (finite_heightOneSpectrum_mem hbad_ne).toFinset
  let B_F : Finset (HeightOneSpectrum (𝓞 F)) := (finite_heightOneSpectrum_mem hbadF_ne).toFinset
  have hmem_BK : ∀ p, p ∈ B_K ↔ badElem ∈ p.asIdeal := fun p ↦ by simp [B_K]
  have hmem_BF : ∀ P, P ∈ B_F ↔ under_prime P ∈ B_K := fun P ↦ by
    simp [B_F, B_K, under_prime]
  -- Local Euler factor match at every good prime `p ∉ B_K`
  let E_AF : HeightOneSpectrum (𝓞 F) → ArithmeticFunction ℤ := fun P ↦
    (AF_W.baseChange (P.adicCompletion F)).localEulerFactor (P.adicCompletionIntegers F)
  let E_A : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun p ↦
    (A_W.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K)
  let E_D : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun p ↦
    (D_W.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K)
  have hgood_match : ∀ p : HeightOneSpectrum (𝓞 K), p ∉ B_K →
      (∏ P ∈ primesOver p, E_AF P) = E_A p * E_D p := by
    intro p hp
    rw [hmem_BK] at hp
    have hnot : ∀ {x y : 𝓞 K}, x * y ∉ p.asIdeal → x ∉ p.asIdeal ∧ y ∉ p.asIdeal :=
      fun h ↦ ⟨fun hx ↦ h (Ideal.mul_mem_right _ _ hx), fun hy ↦ h (Ideal.mul_mem_left _ _ hy)⟩
    have h6 : (6 : 𝓞 K) = 2 * 3 := by norm_num
    obtain ⟨h1, hcΔp⟩ := hnot hp
    obtain ⟨h2, hΔnump⟩ := hnot h1
    obtain ⟨h3, hdnump⟩ := hnot h2
    obtain ⟨h4, hcdp⟩ := hnot h3
    obtain ⟨h5, hcbp⟩ := hnot h4
    obtain ⟨h6p, hcap⟩ := hnot h5
    rw [h6] at h6p
    obtain ⟨h2p, h3p⟩ := hnot h6p
    obtain ⟨S_p, hSp_iff, hSp_eq⟩ := local_euler_match_good ha_fr hb_fr hd_fr hΔ_fr hτ2 hli_K
      h2d_mem p h2p h3p hcap hcbp hcdp hdnump hΔnump hcΔp
    have hSp_eq_over : S_p = primesOver p := by
      ext P; rw [hSp_iff, hmem_primesOver_comap]
    rw [← hSp_eq_over]
    exact hSp_eq
  -- Step 4: Define `U` and `V` as finite products of inverse local polynomials over `B_F` and `B_K`.
  let poly_AF : HeightOneSpectrum (𝓞 F) → ArithmeticFunction ℤ := fun P ↦
    ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers F)))
      (((AF_W.baseChange (P.adicCompletion F)).localPolynomial (P.adicCompletionIntegers F) : ℤ[X]) :
        PowerSeries ℤ)
  let poly_A : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun p ↦
    ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)))
      (((A_W.baseChange (p.adicCompletion K)).localPolynomial (p.adicCompletionIntegers K) : ℤ[X]) :
        PowerSeries ℤ)
  let poly_D : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun p ↦
    ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)))
      (((D_W.baseChange (p.adicCompletion K)).localPolynomial (p.adicCompletionIntegers K) : ℤ[X]) :
        PowerSeries ℤ)
  let U : ArithmeticFunction ℤ := ∏ P ∈ B_F, poly_AF P
  let V : ArithmeticFunction ℤ := ∏ p ∈ B_K, (poly_A p * poly_D p)
  have hU_fsp : FinSuppPos U := finSuppPos_prod B_F poly_AF fun P _ ↦
    (localPolynomial_finSuppPos_and_inv (P.adicCompletionIntegers F)
      (AF_W.baseChange (P.adicCompletion F)) (completionResidueField_finite F P)).1
  have hV_fsp : FinSuppPos V := finSuppPos_prod B_K (fun p ↦ poly_A p * poly_D p) fun p _ ↦
    finSuppPos_mul
      (localPolynomial_finSuppPos_and_inv (p.adicCompletionIntegers K)
        (A_W.baseChange (p.adicCompletion K)) (completionResidueField_finite K p)).1
      (localPolynomial_finSuppPos_and_inv (p.adicCompletionIntegers K)
        (D_W.baseChange (p.adicCompletion K)) (completionResidueField_finite K p)).1
  obtain ⟨S, hS_supp, hS_pos⟩ := hU_fsp
  obtain ⟨T, hT_supp, hT_pos⟩ := hV_fsp
  refine ⟨U, V, S, T, hS_supp, hT_supp, ne_of_gt hS_pos, ne_of_gt hT_pos, ?_⟩
  -- Step 5: Prove `U * (A⁄F).LFunction = V * (A.LFunction * D.LFunction)` coefficientwise!
  have hAF_L : (A⁄F).LFunction = ArithmeticFunction.eulerProduct E_AF := rfl
  have hA_L : A.LFunction = ArithmeticFunction.eulerProduct E_A := rfl
  have hD_L : D.LFunction = ArithmeticFunction.eulerProduct E_D := rfl
  have hNorth_K : Northcott (fun p : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))) :=
    northcott_completionResidueCard K
  have hNorth_F : Northcott (fun P : HeightOneSpectrum (𝓞 F) ↦
      Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers F))) :=
    northcott_completionResidueCard F
  have hconst_AF : ∀ P : HeightOneSpectrum (𝓞 F),
      ((AF_W.baseChange (P.adicCompletion F)).localPowerSeries
        (P.adicCompletionIntegers F)).constantCoeff = 1 := fun P ↦
    (localPolynomial_finSuppPos_and_inv (P.adicCompletionIntegers F)
      (AF_W.baseChange (P.adicCompletion F)) (completionResidueField_finite F P)).2.2
  have hconst_A : ∀ p : HeightOneSpectrum (𝓞 K),
      ((A_W.baseChange (p.adicCompletion K)).localPowerSeries
        (p.adicCompletionIntegers K)).constantCoeff = 1 := fun p ↦
    (localPolynomial_finSuppPos_and_inv (p.adicCompletionIntegers K)
      (A_W.baseChange (p.adicCompletion K)) (completionResidueField_finite K p)).2.2
  have hconst_D : ∀ p : HeightOneSpectrum (𝓞 K),
      ((D_W.baseChange (p.adicCompletion K)).localPowerSeries
        (p.adicCompletionIntegers K)).constantCoeff = 1 := fun p ↦
    (localPolynomial_finSuppPos_and_inv (p.adicCompletionIntegers K)
      (D_W.baseChange (p.adicCompletion K)) (completionResidueField_finite K p)).2.2
  ext n
  -- Find finite sets `s_F₀`, `s_K₀` stabilizing all coefficients `k ≤ n`.
  have hev_AF : ∀ᶠ s in Filter.atTop,
      ∀ k ∈ Finset.range (n + 1), (∏ P ∈ s, E_AF P) k = (A⁄F).LFunction k :=
    (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun k _ ↦
      ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
        (fun P : HeightOneSpectrum (𝓞 F) ↦
          Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers F)))
        (fun P ↦ (AF_W.baseChange (P.adicCompletion F)).localPowerSeries
          (P.adicCompletionIntegers F))
        hconst_AF k
  have hev_A : ∀ᶠ s in Filter.atTop,
      ∀ k ∈ Finset.range (n + 1), (∏ p ∈ s, E_A p) k = A.LFunction k :=
    (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun k _ ↦
      ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
        (fun p : HeightOneSpectrum (𝓞 K) ↦
          Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)))
        (fun p ↦ (A_W.baseChange (p.adicCompletion K)).localPowerSeries
          (p.adicCompletionIntegers K))
        hconst_A k
  have hev_D : ∀ᶠ s in Filter.atTop,
      ∀ k ∈ Finset.range (n + 1), (∏ p ∈ s, E_D p) k = D.LFunction k :=
    (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun k _ ↦
      ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
        (fun p : HeightOneSpectrum (𝓞 K) ↦
          Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)))
        (fun p ↦ (D_W.baseChange (p.adicCompletion K)).localPowerSeries
          (p.adicCompletionIntegers K))
        hconst_D k
  rw [Filter.eventually_atTop] at hev_AF hev_A hev_D
  obtain ⟨s_F₀, hs_F₀⟩ := hev_AF
  obtain ⟨s_A₀, hs_A₀⟩ := hev_A
  obtain ⟨s_D₀, hs_D₀⟩ := hev_D
  let s_K : Finset (HeightOneSpectrum (𝓞 K)) := s_A₀ ∪ s_D₀ ∪ B_K ∪ s_F₀.image under_prime
  let s_F : Finset (HeightOneSpectrum (𝓞 F)) := s_K.biUnion primesOver
  have hs_A_le : s_A₀ ≤ s_K :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have hs_D_le : s_D₀ ≤ s_K :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have hBK_sub : B_K ⊆ s_K := Finset.subset_union_right.trans Finset.subset_union_left
  have hs_F_le : s_F₀ ≤ s_F := by
    intro P hP
    rw [Finset.mem_biUnion]
    exact ⟨under_prime P, Finset.mem_union_right _ (Finset.mem_image_of_mem under_prime hP),
      (hmem_primesOver _ _).mpr rfl⟩
  have hBF_sub : B_F ⊆ s_F := by
    intro P hP
    rw [Finset.mem_biUnion]
    exact ⟨under_prime P, hBK_sub ((hmem_BF P).mp hP), (hmem_primesOver _ _).mpr rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(s_K \ B_K) : Set (HeightOneSpectrum (𝓞 K))) primesOver := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP₁ hP₂
    exact hne (((hmem_primesOver p₁ P).mp hP₁).symm.trans ((hmem_primesOver p₂ P).mp hP₂))
  have hs_F_sdiff : s_F \ B_F = (s_K \ B_K).biUnion primesOver := by
    ext P
    simp only [s_F, Finset.mem_sdiff, Finset.mem_biUnion, hmem_primesOver, hmem_BF]
    constructor
    · rintro ⟨⟨p, hp_sK, rfl⟩, hnotB⟩
      exact ⟨under_prime P, ⟨hp_sK, hnotB⟩, rfl⟩
    · rintro ⟨p, ⟨hp_sK, hnotB⟩, rfl⟩
      exact ⟨⟨under_prime P, hp_sK, rfl⟩, hnotB⟩
  -- Finite Euler product identity!
  have hfin_eq : U * (∏ P ∈ s_F, E_AF P) = V * ((∏ p ∈ s_K, E_A p) * (∏ p ∈ s_K, E_D p)) := by
    have hLHS : U * (∏ P ∈ s_F, E_AF P) = ∏ P ∈ s_F \ B_F, E_AF P := by
      rw [← Finset.prod_sdiff hBF_sub]
      calc U * ((∏ P ∈ s_F \ B_F, E_AF P) * (∏ P ∈ B_F, E_AF P))
          = (U * ∏ P ∈ B_F, E_AF P) * (∏ P ∈ s_F \ B_F, E_AF P) := by ring
        _ = (∏ P ∈ B_F, (poly_AF P * E_AF P)) * (∏ P ∈ s_F \ B_F, E_AF P) := by
            dsimp only [U]; rw [← Finset.prod_mul_distrib]
        _ = 1 * (∏ P ∈ s_F \ B_F, E_AF P) := by
            congr 1
            exact Finset.prod_eq_one fun P _ ↦
              (localPolynomial_finSuppPos_and_inv (P.adicCompletionIntegers F)
                (AF_W.baseChange (P.adicCompletion F)) (completionResidueField_finite F P)).2.1
        _ = ∏ P ∈ s_F \ B_F, E_AF P := one_mul _
    have hRHS : V * ((∏ p ∈ s_K, E_A p) * (∏ p ∈ s_K, E_D p)) =
        ∏ p ∈ s_K \ B_K, (E_A p * E_D p) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_sdiff hBK_sub]
      calc V * ((∏ p ∈ s_K \ B_K, (E_A p * E_D p)) * (∏ p ∈ B_K, (E_A p * E_D p)))
          = (V * ∏ p ∈ B_K, (E_A p * E_D p)) * (∏ p ∈ s_K \ B_K, (E_A p * E_D p)) := by ring
        _ = (∏ p ∈ B_K, ((poly_A p * poly_D p) * (E_A p * E_D p))) *
            (∏ p ∈ s_K \ B_K, (E_A p * E_D p)) := by
            dsimp only [V]; rw [← Finset.prod_mul_distrib]
        _ = 1 * (∏ p ∈ s_K \ B_K, (E_A p * E_D p)) := by
            congr 1
            refine Finset.prod_eq_one fun p _ ↦ ?_
            have hA1 := (localPolynomial_finSuppPos_and_inv (p.adicCompletionIntegers K)
              (A_W.baseChange (p.adicCompletion K)) (completionResidueField_finite K p)).2.1
            have hD1 := (localPolynomial_finSuppPos_and_inv (p.adicCompletionIntegers K)
              (D_W.baseChange (p.adicCompletion K)) (completionResidueField_finite K p)).2.1
            calc (poly_A p * poly_D p) * (E_A p * E_D p)
                = (poly_A p * E_A p) * (poly_D p * E_D p) := by ring
              _ = 1 * 1 := by rw [hA1, hD1]
              _ = 1 := one_mul 1
        _ = ∏ p ∈ s_K \ B_K, (E_A p * E_D p) := one_mul _
    rw [hLHS, hRHS, hs_F_sdiff, Finset.prod_biUnion hdisj]
    exact Finset.prod_congr rfl fun p hp ↦ hgood_match p (Finset.mem_sdiff.mp hp).2
  -- Helper: convolution `(f * g) m` only depends on `f k`, `g k` for `k ≤ m`
  have hmul_congr : ∀ (f₁ f₂ g₁ g₂ : ArithmeticFunction ℤ) (m : ℕ),
      (∀ k ≤ m, f₁ k = f₂ k) → (∀ k ≤ m, g₁ k = g₂ k) → (f₁ * g₁) m = (f₂ * g₂) m := by
    intro f₁ f₂ g₁ g₂ m hf hg
    simp only [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hmul, hmne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : x.1 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hmne) ⟨x.2, hmul.symm⟩
    have hx2 : x.2 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hmne) ⟨x.1, by rw [mul_comm, hmul]⟩
    rw [hf x.1 hx1, hg x.2 hx2]
  have hAF_eq : ∀ k ≤ n, (∏ P ∈ s_F, E_AF P) k = (A⁄F).LFunction k :=
    fun k hk ↦ hs_F₀ s_F hs_F_le k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hA_eq : ∀ k ≤ n, (∏ p ∈ s_K, E_A p) k = A.LFunction k :=
    fun k hk ↦ hs_A₀ s_K hs_A_le k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hD_eq : ∀ k ≤ n, (∏ p ∈ s_K, E_D p) k = D.LFunction k :=
    fun k hk ↦ hs_D₀ s_K hs_D_le k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hAD_eq : ∀ k ≤ n, ((∏ p ∈ s_K, E_A p) * (∏ p ∈ s_K, E_D p)) k =
      (A.LFunction * D.LFunction) k := fun k hk ↦
    hmul_congr _ _ _ _ k (fun j hj ↦ hA_eq j (hj.trans hk)) (fun j hj ↦ hD_eq j (hj.trans hk))
  calc (U * (A⁄F).LFunction) n
      = (U * (∏ P ∈ s_F, E_AF P)) n :=
          hmul_congr U U _ _ n (fun _ _ ↦ rfl) (fun k hk ↦ (hAF_eq k hk).symm)
    _ = (V * ((∏ p ∈ s_K, E_A p) * (∏ p ∈ s_K, E_D p))) n := congrArg (fun f ↦ f n) hfin_eq
    _ = (V * (A.LFunction * D.LFunction)) n :=
          hmul_congr V V _ _ n (fun _ _ ↦ rfl) hAD_eq

