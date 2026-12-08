import OMAReductions.R_oeis_a334164_R1

-- Step oeis-a334164.R1.H1: hypothesis H1 of reduction oeis-a334164.R1
-- Credit: @byenow
-- H1 := ∀ n : ℕ, 1 ≤ n →
--   a (2 ^ n + 1) = 2 ∧ a (3 * 2 ^ (n+1) + 1) = 2 ^ n + 2 ∧
--   a (2 ^ (n+5) - 36) = 23 * 2 ^ n - 24

namespace OMA.P_oeis_a334164_R1_H1

open OMA.S_oeis_a334164

/-! ### Module A: Basic automaton properties, D6 symmetry, Pascal parity -/

lemma neighbors_symm {p q : Site} : q ∈ neighbors p ↔ p ∈ neighbors q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

lemma mem_next_iff {on : Finset Site} {p : Site} :
    p ∈ next on ↔ p ∈ on ∨ (neighbors p ∩ on).card = 1 := by
  simp only [next, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨_, hc⟩)
    · exact Or.inl h
    · exact Or.inr hc
  · rintro (h | hc)
    · exact Or.inl h
    · right
      refine ⟨?_, hc⟩
      have hne : (neighbors p ∩ on).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q, hq⟩ := hne
      rw [Finset.mem_inter] at hq
      exact ⟨q, hq.2, neighbors_symm.mp hq.1⟩

lemma mem_onAfter_succ {t : ℕ} {p : Site} :
    p ∈ onAfter (t + 1) ↔ p ∈ onAfter t ∨ (neighbors p ∩ onAfter t).card = 1 :=
  mem_next_iff

lemma onAfter_subset_succ (t : ℕ) : onAfter t ⊆ onAfter (t + 1) := by
  intro p hp
  exact mem_onAfter_succ.mpr (Or.inl hp)

lemma onAfter_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : onAfter t₁ ⊆ onAfter t₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (onAfter_subset_succ _)

lemma perm_blocked {p : Site} {t : ℕ} (hoff : p ∉ onAfter t)
    (h2 : 2 ≤ (neighbors p ∩ onAfter t).card) :
    ∀ s, t ≤ s → p ∉ onAfter s := by
  intro s hs
  induction hs with
  | refl => exact hoff
  | @step m hm ih =>
    intro hmem
    rcases mem_onAfter_succ.mp hmem with h | h1
    · exact ih h
    · have hsub : neighbors p ∩ onAfter t ⊆ neighbors p ∩ onAfter m :=
        Finset.inter_subset_inter_left (onAfter_mono hm)
      have hle : (neighbors p ∩ onAfter t).card ≤ (neighbors p ∩ onAfter m).card :=
        Finset.card_le_card hsub
      omega

def hexNorm (p : Site) : ℕ :=
  max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)

lemma hexNorm_neighbor_le {p q : Site} (h : q ∈ neighbors p) :
    hexNorm q ≤ hexNorm p + 1 := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  simp only [hexNorm]
  omega

lemma hexNorm_le_of_mem {t : ℕ} {p : Site} (h : p ∈ onAfter t) :
    hexNorm p ≤ t := by
  induction t generalizing p with
  | zero =>
    simp only [onAfter, Finset.mem_singleton] at h
    subst h
    decide
  | succ t ih =>
    rcases mem_onAfter_succ.mp h with h | h1
    · exact (ih h).trans (Nat.le_succ t)
    · have hne : (neighbors p ∩ onAfter t).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q, hq⟩ := hne
      rw [Finset.mem_inter] at hq
      have hqp : p ∈ neighbors q := neighbors_symm.mp hq.1
      have := hexNorm_neighbor_le hqp
      have := ih hq.2
      omega

lemma not_mem_onAfter_of_lt_hexNorm {t : ℕ} {p : Site} (h : t < hexNorm p) :
    p ∉ onAfter t := fun hm => by
  have := hexNorm_le_of_mem hm
  omega

lemma symm_mem_onAfter (e : Site ≃ Site) (h0 : e (0, 0) = (0, 0))
    (hn : ∀ p q, q ∈ neighbors p ↔ e q ∈ neighbors (e p)) :
    ∀ t p, e p ∈ onAfter t ↔ p ∈ onAfter t := by
  intro t
  induction t with
  | zero =>
    intro p
    simp only [onAfter, Finset.mem_singleton]
    constructor
    · intro h
      exact e.injective (h.trans h0.symm)
    · intro h
      rw [h, h0]
  | succ t ih =>
    intro p
    rw [mem_onAfter_succ, mem_onAfter_succ, ih]
    suffices hcard : (neighbors (e p) ∩ onAfter t).card = (neighbors p ∩ onAfter t).card by
      rw [hcard]
    have hbij : (neighbors p ∩ onAfter t).image e = neighbors (e p) ∩ onAfter t := by
      ext q
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
        exact ⟨(hn p r).mp hr1, (ih r).mpr hr2⟩
      · rintro ⟨hq1, hq2⟩
        refine ⟨e.symm q, ⟨?_, ?_⟩, e.apply_symm_apply q⟩
        · exact (hn p (e.symm q)).mpr (by simpa using hq1)
        · exact (ih (e.symm q)).mp (by simpa using hq2)
    rw [← hbij, Finset.card_image_of_injective _ e.injective]

def swapEquiv : Site ≃ Site where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv p := by rcases p with ⟨x, y⟩; rfl
  right_inv p := by rcases p with ⟨x, y⟩; rfl

def rot60Equiv : Site ≃ Site where
  toFun p := (-p.2, p.1 + p.2)
  invFun p := (p.1 + p.2, -p.1)
  left_inv p := by rcases p with ⟨x, y⟩; ext <;> simp
  right_inv p := by rcases p with ⟨x, y⟩; ext <;> simp

lemma swap_mem_onAfter (t : ℕ) (x y : ℤ) :
    (y, x) ∈ onAfter t ↔ (x, y) ∈ onAfter t :=
  symm_mem_onAfter swapEquiv rfl (by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [swapEquiv, Equiv.coe_fn_mk, neighbors, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega) t (x, y)

lemma rot60_mem_onAfter (t : ℕ) (x y : ℤ) :
    (-y, x + y) ∈ onAfter t ↔ (x, y) ∈ onAfter t :=
  symm_mem_onAfter rot60Equiv (by simp [rot60Equiv]) (by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [rot60Equiv, Equiv.coe_fn_mk, neighbors, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega) t (x, y)

lemma mem_onAfter_add_iff_odd_choose :
    ∀ n x y : ℕ, x + y = n → (((x : ℤ), (y : ℤ)) ∈ onAfter n ↔ Odd (n.choose x)) := by
  intro n
  induction n with
  | zero =>
    intro x y hxy
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx; subst hy
    simp [onAfter]
  | succ n ih =>
    intro x y hxy
    have hnorm : hexNorm ((x : ℤ), (y : ℤ)) = n + 1 := by
      simp only [hexNorm]
      omega
    have hoff : ((x : ℤ), (y : ℤ)) ∉ onAfter n :=
      not_mem_onAfter_of_lt_hexNorm (by omega)
    rw [mem_onAfter_succ, or_iff_right hoff]
    by_cases hx : x = 0
    · subst hx
      have hy : y = n + 1 := by omega
      subst hy
      simp only [Nat.cast_zero]
      have hset : neighbors ((0 : ℤ), ((n + 1 : ℕ) : ℤ)) ∩ onAfter n =
          {((0 : ℤ), (n : ℤ))} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_inter, neighbors, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨hnb, hmem⟩
          have hn := hexNorm_le_of_mem hmem
          simp only [hexNorm] at hn
          omega
        · rintro ⟨rfl, rfl⟩
          refine ⟨?_, ?_⟩
          · omega
          · simpa using (ih 0 n (by omega)).mpr (by simp)
      rw [hset]
      simp
    · by_cases hy : y = 0
      · subst hy
        have hx' : x = n + 1 := by omega
        subst hx'
        simp only [Nat.cast_zero]
        have hset : neighbors (((n + 1 : ℕ) : ℤ), (0 : ℤ)) ∩ onAfter n =
            {((n : ℤ), (0 : ℤ))} := by
          ext ⟨u, v⟩
          simp only [Finset.mem_inter, neighbors, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq]
          constructor
          · rintro ⟨hnb, hmem⟩
            have hn := hexNorm_le_of_mem hmem
            simp only [hexNorm] at hn
            omega
          · rintro ⟨rfl, rfl⟩
            refine ⟨?_, ?_⟩
            · omega
            · simpa using (ih n 0 (by omega)).mpr (by simp)
        rw [hset]
        simp
      · obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
        obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy
        have hsub : neighbors (((x' + 1 : ℕ) : ℤ), ((y' + 1 : ℕ) : ℤ)) ∩ onAfter n =
            ({((x' : ℤ), ((y' + 1 : ℕ) : ℤ)), (((x' + 1 : ℕ) : ℤ), (y' : ℤ))} : Finset Site).filter
              (· ∈ onAfter n) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_inter, Finset.mem_filter, neighbors, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hnb, hmem⟩
            have hn := hexNorm_le_of_mem hmem
            simp only [hexNorm] at hn
            exact ⟨by omega, hmem⟩
          · rintro ⟨huv, hmem⟩
            exact ⟨by omega, hmem⟩
        rw [hsub]
        have hne : ((x' : ℤ), ((y' + 1 : ℕ) : ℤ)) ≠ (((x' + 1 : ℕ) : ℤ), (y' : ℤ)) := by
          intro h
          simp only [Prod.mk.injEq] at h
          omega
        have h1 := ih x' (y' + 1) (by omega)
        have h2 := ih (x' + 1) y' (by omega)
        rw [Nat.choose_succ_succ, Nat.odd_add]
        by_cases ha : ((x' : ℤ), ((y' + 1 : ℕ) : ℤ)) ∈ onAfter n <;>
        by_cases hb : (((x' + 1 : ℕ) : ℤ), (y' : ℤ)) ∈ onAfter n
        · have hcard : (({((x' : ℤ), ((y' + 1 : ℕ) : ℤ)), (((x' + 1 : ℕ) : ℤ), (y' : ℤ))} : Finset Site).filter
              (· ∈ onAfter n)).card = 2 := by
            rw [Finset.filter_insert, if_pos ha, Finset.filter_singleton, if_pos hb,
              Finset.card_pair hne]
          rw [hcard]
          have ho1 := h1.mp ha
          have ho2 := h2.mp hb
          simp [ho1, Nat.not_even_iff_odd.mpr ho2]
        · have hcard : (({((x' : ℤ), ((y' + 1 : ℕ) : ℤ)), (((x' + 1 : ℕ) : ℤ), (y' : ℤ))} : Finset Site).filter
              (· ∈ onAfter n)).card = 1 := by
            rw [Finset.filter_insert, if_pos ha, Finset.filter_singleton, if_neg hb]
            simp
          rw [hcard]
          have ho1 := h1.mp ha
          have he2 : Even (n.choose (x' + 1)) := Nat.not_odd_iff_even.mp (fun h => hb (h2.mpr h))
          simp [ho1, he2]
        · have hcard : (({((x' : ℤ), ((y' + 1 : ℕ) : ℤ)), (((x' + 1 : ℕ) : ℤ), (y' : ℤ))} : Finset Site).filter
              (· ∈ onAfter n)).card = 1 := by
            rw [Finset.filter_insert, if_neg ha, Finset.filter_singleton, if_pos hb]
            simp
          rw [hcard]
          have ho1 : ¬ Odd (n.choose x') := fun h => ha (h1.mpr h)
          have ho2 := h2.mp hb
          simp [ho1, Nat.not_even_iff_odd.mpr ho2]
        · have hcard : (({((x' : ℤ), ((y' + 1 : ℕ) : ℤ)), (((x' + 1 : ℕ) : ℤ), (y' : ℤ))} : Finset Site).filter
              (· ∈ onAfter n)).card = 0 := by
            rw [Finset.filter_insert, if_neg ha, Finset.filter_singleton, if_neg hb]
            simp
          rw [hcard]
          have ho1 : ¬ Odd (n.choose x') := fun h => ha (h1.mpr h)
          have he2 : Even (n.choose (x' + 1)) := Nat.not_odd_iff_even.mp (fun h => hb (h2.mpr h))
          simp [ho1, he2]

lemma axis_x_mem {x t : ℕ} : ((x : ℤ), (0 : ℤ)) ∈ onAfter t ↔ x ≤ t := by
  constructor
  · intro h
    have := hexNorm_le_of_mem h
    simp only [hexNorm] at this
    omega
  · intro hle
    have h0 : ((x : ℤ), (0 : ℤ)) ∈ onAfter x :=
      (mem_onAfter_add_iff_odd_choose x x 0 (by omega)).mpr (by simp)
    exact onAfter_mono hle h0

lemma axis_y_mem {y t : ℕ} : ((0 : ℤ), (y : ℤ)) ∈ onAfter t ↔ y ≤ t := by
  rw [← swap_mem_onAfter]
  exact axis_x_mem

/-! ### Odd binomial coefficients via Polynomial (ZMod 2) -/

private lemma odd_iff_zmod2_eq_one (m : ℕ) : Odd m ↔ (m : ZMod 2) = 1 := by
  rw [Nat.odd_iff]
  constructor
  · intro h
    have : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
      simp [ZMod.natCast_mod]
    rw [this, h]
    simp
  · intro h
    have hmod : ((m % 2 : ℕ) : ZMod 2) = 1 := by
      rwa [ZMod.natCast_mod]
    have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
    interval_cases (m % 2)
    · simp at hmod
    · rfl

private lemma polynomial_X_add_one_pow_two_pow (k : ℕ) :
    ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k)) =
      Polynomial.X ^ (2 ^ k) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih]
    have htwo : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [← Polynomial.C_ofNat]
      have h2z : (2 : ZMod 2) = 0 := by decide
      simp [h2z]
    have h2 : ∀ a b : Polynomial (ZMod 2), (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      calc (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
        _ = a ^ 2 + b ^ 2 := by rw [htwo]; ring
    rw [h2, ← pow_mul, one_pow]

private lemma coeff_X_add_one_pow (n m : ℕ) :
    ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ n).coeff m = (n.choose m : ZMod 2) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ n
  · rw [Finset.sum_eq_single m]
    · simp [Polynomial.coeff_X_pow]
    · intro b _ hbm
      have h1 : (Polynomial.X ^ b * 1 ^ (n - b) * (n.choose b : Polynomial (ZMod 2))).coeff m =
          (Polynomial.C (n.choose b : ZMod 2) * Polynomial.X ^ b).coeff m := by
        simp [mul_comm]
      rw [h1, Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hbm)]
    · intro h
      exfalso
      exact h (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    have h1 : (Polynomial.X ^ b * 1 ^ (n - b) * (n.choose b : Polynomial (ZMod 2))).coeff m =
        (Polynomial.C (n.choose b : ZMod 2) * Polynomial.X ^ b).coeff m := by
      simp [mul_comm]
    rw [h1, Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

lemma odd_choose_two_pow_sub_one (k : ℕ) {x : ℕ} (hx : x < 2 ^ k) :
    Odd ((2 ^ k - 1).choose x) := by
  rw [odd_iff_zmod2_eq_one, ← coeff_X_add_one_pow]
  have hD : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by
    rw [← Polynomial.C_1, ← Polynomial.C_neg]
    have h : (-1 : ZMod 2) = 1 := by decide
    simp [h]
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k - 1) =
      ∑ i ∈ Finset.range (2 ^ k), Polynomial.X ^ i := by
    apply mul_left_cancel₀ (show (Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 by
      intro h
      have h1 := congrArg (fun p => p.coeff 1) h
      simp [Polynomial.coeff_one] at h1)
    have hgeom : (Polynomial.X - 1 : Polynomial (ZMod 2)) *
        ∑ i ∈ Finset.range (2 ^ k), Polynomial.X ^ i = Polynomial.X ^ (2 ^ k) - 1 := by
      rw [mul_comm]
      exact geom_sum_mul Polynomial.X (2 ^ k)
    calc
      (Polynomial.X + 1) * (Polynomial.X + 1) ^ (2 ^ k - 1)
          = (Polynomial.X + 1) ^ (2 ^ k) := by
            rw [← pow_succ', Nat.sub_add_cancel hD]
      _ = Polynomial.X ^ (2 ^ k) + 1 := polynomial_X_add_one_pow_two_pow k
      _ = Polynomial.X ^ (2 ^ k) - 1 := by rw [sub_eq_add_neg, hneg1]
      _ = (Polynomial.X - 1) * ∑ i ∈ Finset.range (2 ^ k), Polynomial.X ^ i := hgeom.symm
      _ = (Polynomial.X + 1) * ∑ i ∈ Finset.range (2 ^ k), Polynomial.X ^ i := by
            rw [sub_eq_add_neg, hneg1]
  rw [hpoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single x]
  · simp [Polynomial.coeff_X_pow]
  · intro m _ hmx
    rw [Polynomial.coeff_X_pow, if_neg (Ne.symm hmx)]
  · intro hx'
    exfalso
    exact hx' (Finset.mem_range.mpr hx)

lemma odd_choose_two_pow_add (k : ℕ) {u : ℕ} (hu : u < 2 ^ k) :
    Odd ((2 ^ k + u).choose u) := by
  rw [odd_iff_zmod2_eq_one, ← coeff_X_add_one_pow]
  rw [pow_add, polynomial_X_add_one_pow_two_pow, add_mul, one_mul,
    Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_neg (by omega), zero_add,
    coeff_X_add_one_pow]
  simp

/-! ### Module B: Shell freeze theorem, Part 1, and exterior cone bound -/

lemma shell_sub_one_mem {k x : ℕ} (hx : x < 2 ^ k) :
    ((x : ℤ), ((2 ^ k - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 ^ k - 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  exact (mem_onAfter_add_iff_odd_choose (2 ^ k - 1) x (2 ^ k - 1 - x) (by omega)).mpr
    (odd_choose_two_pow_sub_one k hx)

lemma shell_noncorner_not_mem {k x : ℕ} (hk : 1 ≤ k) (hx0 : 1 ≤ x) (hxD : x < 2 ^ k) (t : ℕ) :
    ((x : ℤ), ((2 ^ k - x : ℕ) : ℤ)) ∉ onAfter t := by
  have hD : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simpa using this
  by_cases ht : t < 2 ^ k - 1
  · exact not_mem_onAfter_of_lt_hexNorm (by simp only [hexNorm]; omega)
  · apply perm_blocked (t := 2 ^ k - 1)
    · exact not_mem_onAfter_of_lt_hexNorm (by simp only [hexNorm]; omega)
    · let p1 : Site := (((x - 1 : ℕ) : ℤ), ((2 ^ k - x : ℕ) : ℤ))
      let p2 : Site := ((x : ℤ), ((2 ^ k - 1 - x : ℕ) : ℤ))
      have hp1 : p1 ∈ neighbors ((x : ℤ), ((2 ^ k - x : ℕ) : ℤ)) ∩ onAfter (2 ^ k - 1) := by
        rw [Finset.mem_inter]
        refine ⟨?_, ?_⟩
        · simp only [p1, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          right; left; exact ⟨by omega, trivial⟩
        · have h := shell_sub_one_mem (k := k) (show x - 1 < 2 ^ k by omega)
          have heq : 2 ^ k - 1 - (x - 1) = 2 ^ k - x := by omega
          simpa [p1, heq] using h
      have hp2 : p2 ∈ neighbors ((x : ℤ), ((2 ^ k - x : ℕ) : ℤ)) ∩ onAfter (2 ^ k - 1) := by
        rw [Finset.mem_inter]
        refine ⟨?_, shell_sub_one_mem (k := k) hxD⟩
        simp only [p2, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        right; right; right; left; exact ⟨trivial, by omega⟩
      have hne : p1 ≠ p2 := by
        intro h
        simp only [p1, p2, Prod.mk.injEq] at h
        omega
      have hsub : ({p1, p2} : Finset Site) ⊆ neighbors ((x : ℤ), ((2 ^ k - x : ℕ) : ℤ)) ∩ onAfter (2 ^ k - 1) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      exact this
    · omega

def cornerSet (D : ℕ) : Finset Site :=
  {((D : ℤ), 0), (0, (D : ℤ)), (-(D : ℤ), (D : ℤ)), (-(D : ℤ), 0), (0, -(D : ℤ)), ((D : ℤ), -(D : ℤ))}

lemma shell_freeze {k : ℕ} (hk : 1 ≤ k) {p : Site} (hp : hexNorm p = 2 ^ k) {t : ℕ} :
    p ∈ onAfter t ↔ 2 ^ k ≤ t ∧ p ∈ cornerSet (2 ^ k) := by
  set D := 2 ^ k
  have hD : 2 ≤ D := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simpa [D] using this
  rcases p with ⟨x, y⟩
  have hfirst : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b = D →
      ((a, b) ∈ onAfter t ↔ D ≤ t ∧ (a, b) ∈ cornerSet D) := by
    intro a b ha hb hab
    by_cases ha0 : a = 0
    · subst ha0
      have hbD : b = D := by omega
      subst hbD
      rw [axis_y_mem]
      simp [cornerSet]
    · by_cases hb0 : b = 0
      · subst hb0
        have haD : a = D := by omega
        subst haD
        rw [axis_x_mem]
        simp [cornerSet]
      · have hnot : (a, b) ∉ onAfter t := by
          have h := shell_noncorner_not_mem hk (x := a.toNat) (by omega) (by omega) t
          have hab' : ((a.toNat : ℤ), ((2 ^ k - a.toNat : ℕ) : ℤ)) = (a, b) := by
            ext <;> omega
          rwa [hab'] at h
        have hnc : (a, b) ∉ cornerSet D := by
          simp only [cornerSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          omega
        simp [hnot, hnc]
  have hrot_corner : ∀ a b : ℤ, (-b, a + b) ∈ cornerSet D ↔ (a, b) ∈ cornerSet D := by
    intro a b
    simp only [cornerSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  simp only [hexNorm] at hp
  by_cases h1 : 0 ≤ x ∧ 0 ≤ y
  · exact hfirst x y h1.1 h1.2 (by omega)
  · by_cases h2 : x ≤ 0 ∧ 0 ≤ x + y
    · have hm : (x, y) ∈ onAfter t ↔ (x + y, -x) ∈ onAfter t := by
        rw [show (x, y) = (-(-x), (x + y) + (-x)) by ext <;> ring, rot60_mem_onAfter]
      have hc : (x, y) ∈ cornerSet D ↔ (x + y, -x) ∈ cornerSet D := by
        rw [show (x, y) = (-(-x), (x + y) + (-x)) by ext <;> ring, hrot_corner]
      rw [hm, hc]
      exact hfirst (x + y) (-x) (by omega) (by omega) (by omega)
    · by_cases h3 : y ≥ 0 ∧ x + y ≤ 0
      · have hm : (x, y) ∈ onAfter t ↔ (y, -(x + y)) ∈ onAfter t := by
          rw [show (x, y) = (-(-x), (x + y) + (-x)) by ext <;> ring, rot60_mem_onAfter]
          rw [show (x + y, -x) = (-( -(x + y)), y + (-(x + y))) by ext <;> ring, rot60_mem_onAfter]
        have hc : (x, y) ∈ cornerSet D ↔ (y, -(x + y)) ∈ cornerSet D := by
          rw [show (x, y) = (-(-x), (x + y) + (-x)) by ext <;> ring, hrot_corner]
          rw [show (x + y, -x) = (-( -(x + y)), y + (-(x + y))) by ext <;> ring, hrot_corner]
        rw [hm, hc]
        exact hfirst y (-(x + y)) (by omega) (by omega) (by omega)
      · by_cases h4 : x ≤ 0 ∧ y ≤ 0
        · have hm : (x, y) ∈ onAfter t ↔ (-x, -y) ∈ onAfter t := by
            rw [show (x, y) = (-(-x), (x + y) + (-x)) by ext <;> ring, rot60_mem_onAfter]
            rw [show (x + y, -x) = (-(-(x + y)), y + (-(x + y))) by ext <;> ring, rot60_mem_onAfter]
            rw [show (y, -(x + y)) = (-(-y), (-x) + (-y)) by ext <;> ring, rot60_mem_onAfter]
          have hc : (x, y) ∈ cornerSet D ↔ (-x, -y) ∈ cornerSet D := by
            rw [show (x, y) = (-(-x), (x + y) + (-x)) by ext <;> ring, hrot_corner]
            rw [show (x + y, -x) = (-(-(x + y)), y + (-(x + y))) by ext <;> ring, hrot_corner]
            rw [show (y, -(x + y)) = (-(-y), (-x) + (-y)) by ext <;> ring, hrot_corner]
          rw [hm, hc]
          exact hfirst (-x) (-y) (by omega) (by omega) (by omega)
        · by_cases h5 : 0 ≤ x ∧ x + y ≤ 0
          · have hm : (x, y) ∈ onAfter t ↔ (-(x + y), x) ∈ onAfter t := by
              rw [← rot60_mem_onAfter t x y, ← rot60_mem_onAfter t (-y) (x + y)]
              have heq : (-(x + y), -y + (x + y)) = (-(x + y), x) := by ext <;> ring
              rw [heq]
            have hc : (x, y) ∈ cornerSet D ↔ (-(x + y), x) ∈ cornerSet D := by
              rw [← hrot_corner x y, ← hrot_corner (-y) (x + y)]
              have heq : (-(x + y), -y + (x + y)) = (-(x + y), x) := by ext <;> ring
              rw [heq]
            rw [hm, hc]
            exact hfirst (-(x + y)) x (by omega) (by omega) (by omega)
          · rw [← rot60_mem_onAfter t x y, ← hrot_corner x y]
            exact hfirst (-y) (x + y) (by omega) (by omega) (by omega)

lemma sampleGeneration_eq_of_bounds {m k : ℕ} (hlo : 2 ^ k < m) (hhi : m ≤ 2 ^ (k + 1)) :
    sampleGeneration m = 2 ^ (k + 1) := by
  unfold sampleGeneration
  congr 1
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow hhi
  · have hlt : k < Nat.clog 2 m := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlo
    omega

lemma part1_eq_two {n : ℕ} (hn : 1 ≤ n) : a (2 ^ n + 1) = 2 := by
  unfold a
  have hD : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    simpa using this
  have hgen : sampleGeneration (2 ^ n + 1) = 2 ^ (n + 1) :=
    sampleGeneration_eq_of_bounds (by omega) (by rw [pow_succ]; omega)
  rw [hgen]
  have hfilter : (Finset.range (2 ^ n + 1)).filter
      (fun x => rowSite (2 ^ n + 1) x ∈ onAfter (2 ^ (n + 1) - 1)) = {0, 2 ^ n} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hmem⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · by_cases hxD : x = 2 ^ n
        · exact Or.inr hxD
        · exfalso
          have hnot := shell_noncorner_not_mem hn (x := x) (by omega) (by omega) (2 ^ (n + 1) - 1)
          have hsite : rowSite (2 ^ n + 1) x = ((x : ℤ), ((2 ^ n - x : ℕ) : ℤ)) := by
            simp only [rowSite]; ext <;> omega
          rw [hsite] at hmem
          exact hnot hmem
    · rintro (rfl | rfl)
      · refine ⟨by omega, ?_⟩
        have : rowSite (2 ^ n + 1) 0 = ((0 : ℤ), ((2 ^ n : ℕ) : ℤ)) := by
          simp [rowSite]
        rw [this, axis_y_mem]
        rw [pow_succ]
        omega
      · refine ⟨by omega, ?_⟩
        have : rowSite (2 ^ n + 1) (2 ^ n) = (((2 ^ n : ℕ) : ℤ), (0 : ℤ)) := by
          simp [rowSite]
        rw [this, axis_x_mem]
        rw [pow_succ]
        omega
  rw [hfilter, Finset.card_pair (by omega)]

def siteSub (p q : Site) : Site := (p.1 - q.1, p.2 - q.2)

lemma hexNorm_siteSub_neighbor_le {p q c : Site} (h : q ∈ neighbors p) :
    hexNorm (siteSub p c) ≤ hexNorm (siteSub q c) + 1 := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  rcases c with ⟨a, b⟩
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  simp only [hexNorm, siteSub]
  omega

lemma exterior_cone {k : ℕ} (hk : 1 ≤ k) :
    ∀ s : ℕ, ∀ p : Site, 2 ^ k < hexNorm p → p ∈ onAfter (2 ^ k + s) →
      ∃ c ∈ cornerSet (2 ^ k), hexNorm (siteSub p c) ≤ s := by
  intro s
  induction s with
  | zero =>
    intro p hp hmem
    have := hexNorm_le_of_mem hmem
    omega
  | succ s ih =>
    intro p hp hmem
    rw [show 2 ^ k + (s + 1) = (2 ^ k + s) + 1 by omega] at hmem
    rcases mem_onAfter_succ.mp hmem with hprev | h1
    · obtain ⟨c, hc, hle⟩ := ih p hp hprev
      exact ⟨c, hc, hle.trans (Nat.le_succ s)⟩
    · have hne : (neighbors p ∩ onAfter (2 ^ k + s)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨q, hq⟩ := hne
      rw [Finset.mem_inter] at hq
      have hqp : p ∈ neighbors q := neighbors_symm.mp hq.1
      have hdiff := hexNorm_neighbor_le hqp
      by_cases hqgt : 2 ^ k < hexNorm q
      · obtain ⟨c, hc, hle⟩ := ih q hqgt hq.2
        exact ⟨c, hc, (hexNorm_siteSub_neighbor_le hq.1).trans (by omega)⟩
      · have hqeq : hexNorm q = 2 ^ k := by omega
        have hqc : q ∈ cornerSet (2 ^ k) := ((shell_freeze hk hqeq).mp hq.2).2
        refine ⟨q, hqc, ?_⟩
        have : hexNorm (siteSub p q) ≤ hexNorm (siteSub q q) + 1 :=
          hexNorm_siteSub_neighbor_le hq.1
        have h0 : hexNorm (siteSub q q) = 0 := by simp [hexNorm, siteSub]
        omega

lemma cornerDist_ge_of_sum {D t : ℕ} {p c : Site} (hc : c ∈ cornerSet D)
    (hsum : (D : ℤ) + (t : ℤ) ≤ p.1 + p.2) :
    t ≤ hexNorm (siteSub p c) := by
  rcases p with ⟨x, y⟩
  rcases c with ⟨a, b⟩
  simp only [cornerSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hc
  simp only [hexNorm, siteSub]
  omega

lemma cornerDist_ge_of_min {D t : ℕ} {p c : Site} (hc : c ∈ cornerSet D)
    (hx : (t : ℤ) ≤ p.1) (hy : (t : ℤ) ≤ p.2) :
    t ≤ hexNorm (siteSub p c) := by
  rcases p with ⟨x, y⟩
  rcases c with ⟨a, b⟩
  simp only [cornerSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hc
  simp only [hexNorm, siteSub]
  omega

lemma cornerDist_ge_of_le {D t : ℕ} {p c : Site} (hc : c ∈ cornerSet D)
    (hx : (t : ℤ) ≤ p.1) (hxy : p.1 ≤ p.2) :
    t ≤ hexNorm (siteSub p c) :=
  cornerDist_ge_of_min hc hx (hx.trans hxy)

/-! ### Module C: Exact Copy Theorem -/

lemma exact_copy_top {k : ℕ} (hk : 1 ≤ k) :
    ∀ s : ℕ, s < 2 ^ k → ∀ u v : ℕ,
      ((u : ℤ), ((2 ^ k + v : ℕ) : ℤ)) ∈ onAfter (2 ^ k + s) ↔
        ((u : ℤ), (v : ℤ)) ∈ onAfter s := by
  set D := 2 ^ k
  have hD : 2 ≤ D := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simpa [D] using this
  intro s
  induction s with
  | zero =>
    intro _ u v
    constructor
    · intro h
      have hnorm : hexNorm ((u : ℤ), ((D + v : ℕ) : ℤ)) ≤ D := by
        simpa using hexNorm_le_of_mem h
      simp only [hexNorm] at hnorm
      have hu : u = 0 := by omega
      have hv : v = 0 := by omega
      subst hu; subst hv
      simp [onAfter]
    · intro h
      simp only [onAfter, Finset.mem_singleton, Prod.mk.injEq] at h
      have hu : u = 0 := by omega
      have hv : v = 0 := by omega
      subst hu; subst hv
      simpa using (axis_y_mem (y := D) (t := D)).mpr le_rfl
  | succ s ih =>
    intro hs u v
    by_cases hu : u = 0
    · subst hu
      simp only [Nat.cast_zero]
      rw [axis_y_mem, axis_y_mem]
      omega
    · by_cases hv : v = 0
      · subst hv
        simp only [Nat.add_zero, Nat.cast_zero]
        rw [axis_x_mem]
        constructor
        · intro h
          have hnorm := hexNorm_le_of_mem h
          simp only [hexNorm] at hnorm
          omega
        · intro hle
          have hfirst : ((u : ℤ), (D : ℤ)) ∈ onAfter (D + u) := by
            have := (mem_onAfter_add_iff_odd_choose (D + u) u D (by omega)).mpr
              (odd_choose_two_pow_add k (by omega))
            simpa [Nat.add_comm] using this
          exact onAfter_mono (by omega) hfirst
      · obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu
        obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
        rw [show D + (s + 1) = (D + s) + 1 by omega]
        rw [mem_onAfter_succ, mem_onAfter_succ, ih (by omega)]
        suffices hcard :
            (neighbors (((u' + 1 : ℕ) : ℤ), ((D + (v' + 1) : ℕ) : ℤ)) ∩ onAfter (D + s)).card =
            (neighbors (((u' + 1 : ℕ) : ℤ), ((v' + 1 : ℕ) : ℤ)) ∩ onAfter s).card by
          rw [hcard]
        let f : Site → Site := fun p => (p.1, p.2 + (D : ℤ))
        have hfinj : Function.Injective f := by
          rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
          simp only [f, Prod.mk.injEq] at h
          ext <;> omega
        have himg : (neighbors (((u' + 1 : ℕ) : ℤ), ((v' + 1 : ℕ) : ℤ)) ∩ onAfter s).image f =
            neighbors (((u' + 1 : ℕ) : ℤ), ((D + (v' + 1) : ℕ) : ℤ)) ∩ onAfter (D + s) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_image, Finset.mem_inter, f]
          constructor
          · rintro ⟨⟨a, b⟩, ⟨hnb, hmem⟩, hxy⟩
            simp only [Prod.mk.injEq] at hxy
            rcases hxy with ⟨rfl, rfl⟩
            have ha0 : 0 ≤ a := by
              simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
              omega
            have hb0 : 0 ≤ b := by
              simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
              omega
            refine ⟨?_, ?_⟩
            · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb ⊢
              omega
            · have hcp := (ih (by omega) a.toNat b.toNat).mpr (by convert hmem using 2 <;> omega)
              convert hcp using 2 <;> omega
          · rintro ⟨hnb, hmem⟩
            have hx0 : 0 ≤ x := by
              simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
              omega
            have hyD : (D : ℤ) ≤ y := by
              simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
              omega
            refine ⟨(x, y - D), ⟨?_, ?_⟩, by ext <;> simp⟩
            · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb ⊢
              omega
            · have hcp := (ih (by omega) x.toNat (y - D).toNat).mp (by convert hmem using 2 <;> omega)
              convert hcp using 2 <;> omega
        rw [← himg, Finset.card_image_of_injective _ hfinj]

lemma exact_copy_right {k : ℕ} (hk : 1 ≤ k) {s : ℕ} (hs : s < 2 ^ k) (u v : ℕ) :
    (((2 ^ k + u : ℕ) : ℤ), (v : ℤ)) ∈ onAfter (2 ^ k + s) ↔
      ((u : ℤ), (v : ℤ)) ∈ onAfter s := by
  rw [← swap_mem_onAfter, exact_copy_top hk s hs v u, swap_mem_onAfter]

/-! ### Module D: Part 2 — a (3 * 2 ^ (n + 1) + 1) = 2 ^ n + 2 -/

lemma shifted_pascal {k : ℕ} (hk : 1 ≤ k) :
    ∀ m u v : ℕ, u + v = m → 1 ≤ u → u + 2 * v < 2 ^ k →
      ((((u + v : ℕ) : ℤ), ((2 ^ k - v : ℕ) : ℤ)) ∈ onAfter (2 ^ k + m) ↔
        Odd ((u - 1 + v).choose v)) := by
  set D := 2 ^ k
  intro m
  induction m with
  | zero =>
    intro u v hm hu _
    omega
  | succ m ih =>
    intro u v hm hu huv
    have hnorm : D < hexNorm (((u + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ)) := by
      simp only [hexNorm]; omega
    have hoff : (((u + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ)) ∉ onAfter (D + m) := by
      intro hmem
      obtain ⟨c, hc, hle⟩ := exterior_cone hk m _ hnorm hmem
      have hge := cornerDist_ge_of_min (p := (((u + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ))) (t := u + v) hc (by omega) (by omega)
      omega
    rw [show D + (m + 1) = (D + m) + 1 by omega, mem_onAfter_succ, or_iff_right hoff]
    have hnb_filter : ∀ a b : ℤ,
        (a, b) ∈ neighbors (((u + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ)) →
        (a, b) ∈ onAfter (D + m) →
        (a = ((u + v - 1 : ℕ) : ℤ) ∧ b = ((D - v : ℕ) : ℤ)) ∨
        (a = ((u + v - 1 : ℕ) : ℤ) ∧ b = ((D - v + 1 : ℕ) : ℤ)) := by
      intro a b hnb hmem
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
      by_cases hpred :
          (a = ((u + v - 1 : ℕ) : ℤ) ∧ b = ((D - v : ℕ) : ℤ)) ∨
          (a = ((u + v - 1 : ℕ) : ℤ) ∧ b = ((D - v + 1 : ℕ) : ℤ))
      · exact hpred
      · exfalso
        by_cases hshell : a + b = D
        · have hnc := shell_noncorner_not_mem hk (x := a.toNat) (by omega) (by omega) (D + m)
          have hab : ((a.toNat : ℤ), ((2 ^ k - a.toNat : ℕ) : ℤ)) = (a, b) := by ext <;> omega
          rw [hab] at hnc
          exact hnc hmem
        · have hgt : D < hexNorm (a, b) := by simp only [hexNorm]; omega
          obtain ⟨c, hc, hle⟩ := exterior_cone hk m (a, b) hgt hmem
          have hge := cornerDist_ge_of_min (p := (a, b)) (t := m + 1) hc (by omega) (by omega)
          omega
    by_cases hv : v = 0
    · subst hv
      have hu' : u = m + 1 := by omega
      subst hu'
      have hset : neighbors (((m + 1 : ℕ) : ℤ), (D : ℤ)) ∩ onAfter (D + m) =
          {((m : ℤ), (D : ℤ))} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_inter, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hnb, hmem⟩
          rcases hnb_filter a b hnb hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · omega
          · exfalso
            have hle := hexNorm_le_of_mem hmem
            simp only [hexNorm] at hle
            omega
        · rintro ⟨rfl, rfl⟩
          refine ⟨?_, ?_⟩
          · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            right; left; exact ⟨by omega, trivial⟩
          · have hcp := (exact_copy_top hk m (by omega) m 0).mpr (axis_x_mem.mpr le_rfl)
            simpa only [Nat.add_zero] using hcp
      simp only [Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right]
      rw [hset]
      simp
    · obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
      by_cases hu1 : u = 1
      · subst hu1
        have hvm : v' + 1 = m := by omega
        have hset : neighbors (((1 + (v' + 1) : ℕ) : ℤ), ((D - (v' + 1) : ℕ) : ℤ)) ∩ onAfter (D + m) =
            {(((1 + v' : ℕ) : ℤ), ((D - v' : ℕ) : ℤ))} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_inter, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hnb, hmem⟩
            rcases hnb_filter a b hnb hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exfalso
              have hnc := shell_noncorner_not_mem hk (x := m) (by omega) (by omega) (D + m)
              have hab : ((m : ℤ), ((2 ^ k - m : ℕ) : ℤ)) = (a, b) := by ext <;> omega
              rw [hab] at hnc
              exact hnc hmem
            · omega
          · rintro ⟨rfl, rfl⟩
            refine ⟨?_, ?_⟩
            · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              right; right; right; right; right; exact ⟨by omega, by omega⟩
            · have hrec := (ih 1 v' (by omega) le_rfl (by omega)).mpr (by simp)
              simpa using hrec
        rw [hset]
        simp
      · obtain ⟨u', hu'⟩ := Nat.exists_eq_succ_of_ne_zero (show u - 1 ≠ 0 by omega)
        let p1 : Site := (((u - 1 + (v' + 1) : ℕ) : ℤ), ((D - (v' + 1) : ℕ) : ℤ))
        let p2 : Site := (((u + v' : ℕ) : ℤ), ((D - v' : ℕ) : ℤ))
        have hsub : neighbors (((u + (v' + 1) : ℕ) : ℤ), ((D - (v' + 1) : ℕ) : ℤ)) ∩ onAfter (D + m) =
            ({p1, p2} : Finset Site).filter (· ∈ onAfter (D + m)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            p1, p2, Prod.mk.injEq]
          constructor
          · rintro ⟨hnb, hmem⟩
            rcases hnb_filter a b hnb hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact ⟨Or.inl ⟨by omega, by omega⟩, hmem⟩
            · exact ⟨Or.inr ⟨by omega, by omega⟩, hmem⟩
          · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hmem⟩
            · refine ⟨?_, hmem⟩
              simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              right; left; exact ⟨by omega, trivial⟩
            · refine ⟨?_, hmem⟩
              simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              right; right; right; right; right; exact ⟨by omega, by omega⟩
        rw [hsub]
        have hne : p1 ≠ p2 := by
          intro h
          simp only [p1, p2, Prod.mk.injEq] at h
          omega
        have h1 : p1 ∈ onAfter (D + m) ↔ Odd ((u' + (v' + 1)).choose (v' + 1)) := by
          have := ih (u - 1) (v' + 1) (by omega) (by omega) (by omega)
          have heq : u - 1 - 1 + (v' + 1) = u' + (v' + 1) := by omega
          simpa [p1, heq] using this
        have h2 : p2 ∈ onAfter (D + m) ↔ Odd ((u' + 1 + v').choose v') := by
          have := ih u v' (by omega) (by omega) (by omega)
          have heq : u - 1 + v' = u' + 1 + v' := by omega
          simpa [p2, heq] using this
        have hchoose : (u - 1 + (v' + 1)).choose (v' + 1) =
            (u' + 1 + v').choose v' + (u' + (v' + 1)).choose (v' + 1) := by
          have h1' : u - 1 + (v' + 1) = (u' + 1 + v') + 1 := by omega
          have h2' : u' + (v' + 1) = u' + 1 + v' := by omega
          rw [h1', h2', Nat.choose_succ_succ]
        rw [hchoose, Nat.odd_add]
        by_cases ha : p1 ∈ onAfter (D + m) <;> by_cases hb : p2 ∈ onAfter (D + m)
        · have hc : (({p1, p2} : Finset Site).filter (· ∈ onAfter (D + m))).card = 2 := by
            rw [Finset.filter_insert, if_pos ha, Finset.filter_singleton, if_pos hb, Finset.card_pair hne]
          rw [hc]
          have ho1 := h1.mp ha
          have ho2 := h2.mp hb
          simp [ho2, Nat.not_even_iff_odd.mpr ho1]
        · have hc : (({p1, p2} : Finset Site).filter (· ∈ onAfter (D + m))).card = 1 := by
            rw [Finset.filter_insert, if_pos ha, Finset.filter_singleton, if_neg hb]
            simp
          rw [hc]
          have ho1 := h1.mp ha
          have ho2 : ¬ Odd ((u' + 1 + v').choose v') := fun h => hb (h2.mpr h)
          simp [ho2, Nat.not_even_iff_odd.mpr ho1]
        · have hc : (({p1, p2} : Finset Site).filter (· ∈ onAfter (D + m))).card = 1 := by
            rw [Finset.filter_insert, if_neg ha, Finset.filter_singleton, if_pos hb]
            simp
          rw [hc]
          have he1 : Even ((u' + (v' + 1)).choose (v' + 1)) :=
            Nat.not_odd_iff_even.mp (fun h => ha (h1.mpr h))
          have ho2 := h2.mp hb
          simp [ho2, he1]
        · have hc : (({p1, p2} : Finset Site).filter (· ∈ onAfter (D + m))).card = 0 := by
            rw [Finset.filter_insert, if_neg ha, Finset.filter_singleton, if_neg hb]
            simp
          rw [hc]
          have he1 : Even ((u' + (v' + 1)).choose (v' + 1)) :=
            Nat.not_odd_iff_even.mp (fun h => ha (h1.mpr h))
          have ho2 : ¬ Odd ((u' + 1 + v').choose v') := fun h => hb (h2.mpr h)
          simp [ho2, he1]

lemma wall_x_not_mem {n : ℕ} (hn : 1 ≤ n) :
    let H := 2 ^ (n + 1)
    let D := 2 ^ (n + 2)
    ∀ y : ℕ, H + 1 ≤ y → y < D → ∀ t : ℕ, (((H + 1 : ℕ) : ℤ), (y : ℤ)) ∉ onAfter t := by
  intro H D y hy1 hy2 t
  have hH : 4 ≤ H := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n + 1 by omega)
    simpa [H] using this
  have hD : D = 2 * H := by simp [D, H, pow_succ]; ring
  have hk : 1 ≤ n + 2 := by omega
  have hline : ∀ v : ℕ, v < H → ((H : ℤ), ((D - v : ℕ) : ℤ)) ∈ onAfter (D + H) := by
    intro v hv
    have hsp := (shifted_pascal hk H (H - v) v (by omega) (by omega) (by omega)).mpr
      (by
        have heq : H - v - 1 + v = 2 ^ (n + 1) - 1 := by omega
        rw [heq]
        exact odd_choose_two_pow_sub_one (n + 1) hv)
    have h1 : H - v + v = H := by omega
    simpa [h1] using hsp
  by_cases ht : t < D + H
  · intro hmem
    have hmem' := onAfter_mono (show t ≤ D + H by omega) hmem
    have hnorm : D < hexNorm (((H + 1 : ℕ) : ℤ), (y : ℤ)) := by simp only [hexNorm]; omega
    obtain ⟨c, hc, hle⟩ := exterior_cone hk H _ hnorm hmem'
    have hge := cornerDist_ge_of_min (p := (((H + 1 : ℕ) : ℤ), (y : ℤ))) (t := H + 1) hc (by omega) (by omega)
    omega
  · apply perm_blocked (t := D + H)
    · intro hmem
      have hnorm : D < hexNorm (((H + 1 : ℕ) : ℤ), (y : ℤ)) := by simp only [hexNorm]; omega
      obtain ⟨c, hc, hle⟩ := exterior_cone hk H _ hnorm hmem
      have hge := cornerDist_ge_of_min (p := (((H + 1 : ℕ) : ℤ), (y : ℤ))) (t := H + 1) hc (by omega) (by omega)
      omega
    · let p1 : Site := ((H : ℤ), (y : ℤ))
      let p2 : Site := ((H : ℤ), ((y + 1 : ℕ) : ℤ))
      have hp1 : p1 ∈ neighbors (((H + 1 : ℕ) : ℤ), (y : ℤ)) ∩ onAfter (D + H) := by
        rw [Finset.mem_inter]
        refine ⟨?_, ?_⟩
        · simp only [p1, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          right; left; exact ⟨by omega, trivial⟩
        · have h := hline (D - y) (by omega)
          have heq : D - (D - y) = y := by omega
          simpa [p1, heq] using h
      have hp2 : p2 ∈ neighbors (((H + 1 : ℕ) : ℤ), (y : ℤ)) ∩ onAfter (D + H) := by
        rw [Finset.mem_inter]
        refine ⟨?_, ?_⟩
        · simp only [p2, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          right; right; right; right; right; exact ⟨by omega, by omega⟩
        · have h := hline (D - (y + 1)) (by omega)
          have heq : D - (D - (y + 1)) = y + 1 := by omega
          simpa [p2, heq] using h
      have hne : p1 ≠ p2 := by
        intro h
        simp only [p1, p2, Prod.mk.injEq] at h
        omega
      have hsub : ({p1, p2} : Finset Site) ⊆ neighbors (((H + 1 : ℕ) : ℤ), (y : ℤ)) ∩ onAfter (D + H) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      exact this
    · omega

def inBox (H : ℕ) (p : Site) : Prop :=
  (H + 2 : ℤ) ≤ p.1 ∧ p.1 < (2 * H : ℤ) ∧ (H + 2 : ℤ) ≤ p.2 ∧ p.2 < (2 * H : ℤ)

def phi (H : ℕ) (p : Site) : ℤ :=
  min (max ((3 * H + 1 : ℤ) - p.2) p.1) (max ((3 * H + 1 : ℤ) - p.1) p.2)

lemma phi_neighbor_le {H : ℕ} {p q : Site} (h : q ∈ neighbors p) :
    phi H p ≤ phi H q + 1 := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  simp only [phi]
  omega

lemma box_phi_bound {n : ℕ} (hn : 1 ≤ n) :
    let H := 2 ^ (n + 1)
    let D := 2 ^ (n + 2)
    ∀ s : ℕ, ∀ p : Site, inBox H p → p ∈ onAfter (D + s) → phi H p ≤ (s : ℤ) := by
  intro H D
  have hH : 4 ≤ H := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n + 1 by omega)
    simpa [H] using this
  have hD : D = 2 * H := by simp [D, H, pow_succ]; ring
  have hk : 1 ≤ n + 2 := by omega
  intro s
  induction s with
  | zero =>
    intro p hp hmem
    have hnorm := hexNorm_le_of_mem hmem
    simp only [hexNorm] at hnorm
    rcases p with ⟨x, y⟩
    simp only [inBox] at hp
    omega
  | succ s ih =>
    intro p hp hmem
    rw [show D + (s + 1) = (D + s) + 1 by omega] at hmem
    rcases mem_onAfter_succ.mp hmem with hprev | h1
    · exact (ih p hp hprev).trans (by omega)
    · have hne : (neighbors p ∩ onAfter (D + s)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨q, hq⟩ := hne
      rw [Finset.mem_inter] at hq
      have hlip := phi_neighbor_le (H := H) hq.1
      by_cases hqin : inBox H q
      · have := ih q hqin hq.2
        omega
      · rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        simp only [inBox] at hp hqin
        have hnb := hq.1
        simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
        have hqnorm := hexNorm_le_of_mem hq.2
        simp only [hexNorm] at hqnorm
        -- Either qx = H+1 (wall unless qy = D), or qy = H+1 (wall unless qx = D), or qx = D, or qy = D
        by_cases hwx : qx = (H + 1 : ℤ) ∧ qy < (2 * H : ℤ)
        · exfalso
          have hw := wall_x_not_mem hn qy.toNat (by omega) (by omega) (D + s)
          apply hw
          convert hq.2 using 2 <;> omega
        · by_cases hwy : qy = (H + 1 : ℤ) ∧ qx < (2 * H : ℤ)
          · exfalso
            have hw := wall_x_not_mem hn qx.toNat (by omega) (by omega) (D + s)
            apply hw
            rw [← swap_mem_onAfter]
            convert hq.2 using 2 <;> omega
          · -- Must have qx = D or qy = D; in both cases phi H (qx, qy) ≤ s
            have hqphi : phi H (qx, qy) ≤ (s : ℤ) := by
              simp only [phi]
              omega
            omega

lemma part2_eq {n : ℕ} (hn : 1 ≤ n) : a (3 * 2 ^ (n + 1) + 1) = 2 ^ n + 2 := by
  set H := 2 ^ (n + 1)
  set D := 2 ^ (n + 2)
  have hH2 : H = 2 * 2 ^ n := by simp [H, pow_succ]; ring
  have hH4 : 4 ≤ H := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n + 1 by omega)
    simpa [H] using this
  have hD : D = 2 * H := by simp [D, H, pow_succ]; ring
  have hk : 1 ≤ n + 2 := by omega
  have hlen : 3 * 2 ^ (n + 1) + 1 = D + H + 1 := by omega
  have hgen : sampleGeneration (3 * 2 ^ (n + 1) + 1) = 2 * D := by
    rw [show 2 * D = 2 ^ (n + 3) by simp [D, pow_succ]; ring]
    apply sampleGeneration_eq_of_bounds (k := n + 2)
    · simp only [D, hD]; omega
    · simp only [pow_succ, D, hD]; omega
  -- Helper: B(v) = (H + 1 + v, D - v) is ON at D + H + 1 + v for 0 ≤ v ≤ H/2 - 1
  have hB : ∀ v : ℕ, v < 2 ^ n →
      (((H + 1 + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ)) ∈ onAfter (D + H + 1 + v) := by
    intro v
    induction v with
    | zero =>
      intro _
      have := (exact_copy_top hk (H + 1) (by omega) (H + 1) 0).mpr (axis_x_mem.mpr le_rfl)
      convert this using 2 <;> omega
    | succ v ih =>
      intro hv
      have hv' : v < 2 ^ n := by omega
      have hprev := ih hv'
      rw [show D + H + 1 + (v + 1) = (D + H + 1 + v) + 1 by omega, mem_onAfter_succ]
      right
      have hset : neighbors (((H + 1 + (v + 1) : ℕ) : ℤ), ((D - (v + 1) : ℕ) : ℤ)) ∩
          onAfter (D + H + 1 + v) =
          {(((H + 1 + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ))} := by
        ext ⟨qx, qy⟩
        simp only [Finset.mem_inter, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hnb, hmem⟩
          by_cases hqeq : qx = ((H + 1 + v : ℕ) : ℤ) ∧ qy = ((D - v : ℕ) : ℤ)
          · exact hqeq
          · exfalso
            simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
            by_cases htop : qy = (D : ℤ)
            · -- v = 0 and q = (H + 2, D), hexNorm = D + H + 2 > D + H + 1
              have hle := hexNorm_le_of_mem hmem
              simp only [hexNorm] at hle
              omega
            · by_cases hwall : qx = (H + 1 : ℤ)
              · have hw := wall_x_not_mem hn qy.toNat (by omega) (by omega) (D + H + 1 + v)
                apply hw
                convert hmem using 2 <;> omega
              · have hbox : inBox H (qx, qy) := by
                  simp only [inBox]; omega
                have hphi := box_phi_bound hn (H + 1 + v) (qx, qy) hbox
                  (by convert hmem using 2; omega)
                simp only [phi] at hphi
                omega
        · rintro ⟨rfl, rfl⟩
          refine ⟨?_, hprev⟩
          simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          omega
      rw [hset]
      simp
  -- Helper: A(v) = (H + v, D - v) for 1 ≤ v < 2^n: odd v -> permanently OFF; even v -> ON at D + H + 1 + v
  have hA : ∀ v : ℕ, 1 ≤ v → v < 2 ^ n →
      (Odd v → ∀ t : ℕ, (((H + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ)) ∉ onAfter t) ∧
      (Even v → (((H + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ)) ∈ onAfter (D + H + 1 + v)) := by
    intro v
    induction v with
    | zero =>
      intro h1 _
      omega
    | succ v ih =>
      intro _ hv
      by_cases hv0 : v = 0
      · subst hv0
        refine ⟨fun _ t => ?_, fun hev => by exfalso; exact (Nat.not_even_one hev)⟩
        exact wall_x_not_mem hn (D - 1) (by omega) (by omega) t
      · have ih' := ih (by omega) (by omega)
        constructor
        · -- v + 1 is odd, so v is even: A(v) and B(v) are both ON at D + H + 1 + v!
          intro hodd t
          have hev : Even v := by
            rw [Nat.odd_iff] at hodd
            rw [Nat.even_iff]
            omega
          have hAv := ih'.2 hev
          have hBv := hB v (by omega)
          have hbox : inBox H (((H + (v + 1) : ℕ) : ℤ), ((D - (v + 1) : ℕ) : ℤ)) := by
            simp only [inBox]; omega
          have hoff : (((H + (v + 1) : ℕ) : ℤ), ((D - (v + 1) : ℕ) : ℤ)) ∉
              onAfter (D + H + 1 + v) := by
            intro hmem
            have hphi := box_phi_bound hn (H + 1 + v) _ hbox (by convert hmem using 2; omega)
            simp only [phi] at hphi
            omega
          by_cases ht : t < D + H + 1 + v
          · exact fun hm => hoff (onAfter_mono (by omega) hm)
          · apply perm_blocked hoff _ t (by omega)
            let p1 : Site := (((H + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ))
            let p2 : Site := (((H + 1 + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ))
            have hne : p1 ≠ p2 := by
              intro h; simp only [p1, p2, Prod.mk.injEq] at h; omega
            have hsub : ({p1, p2} : Finset Site) ⊆
                neighbors (((H + (v + 1) : ℕ) : ℤ), ((D - (v + 1) : ℕ) : ℤ)) ∩
                  onAfter (D + H + 1 + v) := by
              intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rw [Finset.mem_inter]
              rcases hq with rfl | rfl
              · refine ⟨?_, hAv⟩
                simp only [p1, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
                omega
              · refine ⟨?_, hBv⟩
                simp only [p2, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
                omega
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hne] at this
            exact this
        · -- v + 1 is even, so v is odd: A(v) is permanently OFF, B(v) is ON at D + H + 1 + v!
          intro hev
          have hodd : Odd v := by
            rw [Nat.even_iff] at hev
            rw [Nat.odd_iff]
            omega
          have hAv_off := ih'.1 hodd (D + H + 1 + v)
          have hBv := hB v (by omega)
          rw [show D + H + 1 + (v + 1) = (D + H + 1 + v) + 1 by omega, mem_onAfter_succ]
          right
          have hset : neighbors (((H + (v + 1) : ℕ) : ℤ), ((D - (v + 1) : ℕ) : ℤ)) ∩
              onAfter (D + H + 1 + v) =
              {(((H + 1 + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ))} := by
            ext ⟨qx, qy⟩
            simp only [Finset.mem_inter, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hnb, hmem⟩
              by_cases hqeq : qx = ((H + 1 + v : ℕ) : ℤ) ∧ qy = ((D - v : ℕ) : ℤ)
              · exact hqeq
              · exfalso
                simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
                by_cases hqAv : qx = ((H + v : ℕ) : ℤ) ∧ qy = ((D - v : ℕ) : ℤ)
                · exact hAv_off (by rcases hqAv with ⟨rfl, rfl⟩; exact hmem)
                · by_cases hwall : qx = (H + 1 : ℤ)
                  · have hw := wall_x_not_mem hn qy.toNat (by omega) (by omega) (D + H + 1 + v)
                    apply hw
                    convert hmem using 2 <;> omega
                  · have hbox : inBox H (qx, qy) := by
                      simp only [inBox]; omega
                    have hphi := box_phi_bound hn (H + 1 + v) (qx, qy) hbox
                      (by convert hmem using 2; omega)
                    simp only [phi] at hphi
                    omega
            · rintro ⟨rfl, rfl⟩
              refine ⟨?_, hBv⟩
              simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              omega
          rw [hset]
          simp
  -- Center point v = 2^n (i.e. (H + 2^n, H + 2^n)) is permanently OFF
  have hcenter : ∀ t : ℕ, (((H + 2 ^ n : ℕ) : ℤ), ((H + 2 ^ n : ℕ) : ℤ)) ∉ onAfter t := by
    have hbox : inBox H (((H + 2 ^ n : ℕ) : ℤ), ((H + 2 ^ n : ℕ) : ℤ)) := by
      simp only [inBox]; omega
    have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hBtop : (((H + 2 ^ n : ℕ) : ℤ), ((H + 2 ^ n + 1 : ℕ) : ℤ)) ∈ onAfter (D + H + 2 ^ n) := by
      have h := hB (2 ^ n - 1) (by omega)
      convert h using 2 <;> omega
    have hBtop_swap : (((H + 2 ^ n + 1 : ℕ) : ℤ), ((H + 2 ^ n : ℕ) : ℤ)) ∈
        onAfter (D + H + 2 ^ n) := by
      rw [swap_mem_onAfter]
      exact hBtop
    have hoff : (((H + 2 ^ n : ℕ) : ℤ), ((H + 2 ^ n : ℕ) : ℤ)) ∉ onAfter (D + H + 2 ^ n) := by
      intro hmem
      have hphi := box_phi_bound hn (H + 2 ^ n) _ hbox (by convert hmem using 2; omega)
      simp only [phi] at hphi
      omega
    intro t
    by_cases ht : t < D + H + 2 ^ n
    · exact fun hm => hoff (onAfter_mono (by omega) hm)
    · apply perm_blocked hoff _ t (by omega)
      let p1 : Site := (((H + 2 ^ n : ℕ) : ℤ), ((H + 2 ^ n + 1 : ℕ) : ℤ))
      let p2 : Site := (((H + 2 ^ n + 1 : ℕ) : ℤ), ((H + 2 ^ n : ℕ) : ℤ))
      have hne : p1 ≠ p2 := by intro h; simp only [p1, p2, Prod.mk.injEq] at h; omega
      have hsub : ({p1, p2} : Finset Site) ⊆
          neighbors (((H + 2 ^ n : ℕ) : ℤ), ((H + 2 ^ n : ℕ) : ℤ)) ∩ onAfter (D + H + 2 ^ n) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_inter]
        rcases hq with rfl | rfl
        · refine ⟨?_, hBtop⟩
          simp only [p1, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          right; right; left; exact ⟨trivial, by omega⟩
        · refine ⟨?_, hBtop_swap⟩
          simp only [p2, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          left; exact ⟨by omega, trivial⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      exact this
  -- Now compute a (D + H + 1) by characterizing the exact filtered Finset!
  unfold a
  rw [hgen]
  set S := (Finset.range (3 * 2 ^ (n + 1) + 1)).filter
      (fun x => rowSite (3 * 2 ^ (n + 1) + 1) x ∈ onAfter (2 * D - 1))
  -- Exact membership characterization of S
  have hmemS : ∀ x : ℕ, x ∈ S ↔
      x = 0 ∨ x = H ∨ x = D ∨ x = D + H ∨
      (∃ j : ℕ, 1 ≤ j ∧ j < 2 ^ (n - 1) ∧ x = H + 2 * j) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j < 2 ^ (n - 1) ∧ x = D - 2 * j) := by
    have hpow2 : 2 * 2 ^ (n - 1) = 2 ^ n := by
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    intro x
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hmem⟩
      -- Case split on x
      by_cases hx1 : x ≤ H
      · -- Left exact copy: rowSite = (x, D + (H - x))
        have hsite : rowSite (3 * 2 ^ (n + 1) + 1) x = ((x : ℤ), ((D + (H - x) : ℕ) : ℤ)) := by
          simp only [rowSite]; ext <;> omega
        rw [hsite, show 2 * D - 1 = D + (D - 1) by omega] at hmem
        have hcp : ((x : ℤ), ((H - x : ℕ) : ℤ)) ∈ onAfter (D - 1) :=
          (exact_copy_top hk (D - 1) (by omega) x (H - x)).mp hmem
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · by_cases hxH : x = H
          · exact Or.inr (Or.inl hxH)
          · exfalso
            have hnot := shell_noncorner_not_mem (show 1 ≤ n + 1 by omega) (x := x)
              (by omega) (by omega) (D - 1)
            exact hnot hcp
      · by_cases hx2 : D ≤ x
        · -- Right exact copy: rowSite = (D + (x - D), D + H - x)
          have hsite : rowSite (3 * 2 ^ (n + 1) + 1) x =
              (((D + (x - D) : ℕ) : ℤ), ((D + H - x : ℕ) : ℤ)) := by
            simp only [rowSite]; ext <;> omega
          rw [hsite, show 2 * D - 1 = D + (D - 1) by omega] at hmem
          have hcp : (((x - D : ℕ) : ℤ), ((D + H - x : ℕ) : ℤ)) ∈ onAfter (D - 1) :=
            (exact_copy_right hk (by omega) (x - D) (D + H - x)).mp hmem
          by_cases hxD : x = D
          · exact Or.inr (Or.inr (Or.inl hxD))
          · by_cases hxDH : x = D + H
            · exact Or.inr (Or.inr (Or.inr (Or.inl hxDH)))
            · exfalso
              have hnot := shell_noncorner_not_mem (show 1 ≤ n + 1 by omega) (x := x - D)
                (by omega) (by omega) (D - 1)
              have heq : 2 ^ (n + 1) - (x - D) = D + H - x := by omega
              rw [heq] at hnot
              exact hnot hcp
        · -- Middle gap: H + 1 ≤ x < D
          by_cases hmid : x < H + 2 ^ n
          · set v := x - H
            have hv1 : 1 ≤ v := by omega
            have hv2 : v < 2 ^ n := by omega
            have hsite : rowSite (3 * 2 ^ (n + 1) + 1) x =
                (((H + v : ℕ) : ℤ), ((D - v : ℕ) : ℤ)) := by
              simp only [rowSite]; ext <;> omega
            rw [hsite] at hmem
            by_cases hodd : Odd v
            · exfalso
              exact (hA v hv1 hv2).1 hodd (2 * D - 1) hmem
            · have hev : Even v := Nat.not_odd_iff_even.mp hodd
              obtain ⟨j, hj⟩ := hev
              right; right; right; right; left
              exact ⟨j, by omega, by omega, by omega⟩
          · by_cases hcen : x = H + 2 ^ n
            · exfalso
              have hsite : rowSite (3 * 2 ^ (n + 1) + 1) x =
                  (((H + 2 ^ n : ℕ) : ℤ), ((H + 2 ^ n : ℕ) : ℤ)) := by
                simp only [rowSite]; ext <;> omega
              rw [hsite] at hmem
              exact hcenter (2 * D - 1) hmem
            · -- Symmetric right half of gap: H + 2^n < x < D
              set v := D - x
              have hv1 : 1 ≤ v := by omega
              have hv2 : v < 2 ^ n := by omega
              have hsite : rowSite (3 * 2 ^ (n + 1) + 1) x =
                  (((D - v : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) := by
                simp only [rowSite]; ext <;> omega
              rw [hsite, swap_mem_onAfter] at hmem
              by_cases hodd : Odd v
              · exfalso
                exact (hA v hv1 hv2).1 hodd (2 * D - 1) hmem
              · have hev : Even v := Nat.not_odd_iff_even.mp hodd
                obtain ⟨j, hj⟩ := hev
                right; right; right; right; right
                exact ⟨j, by omega, by omega, by omega⟩
    · rintro (rfl | rfl | rfl | rfl | ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩)
      · refine ⟨by omega, ?_⟩
        have : rowSite (3 * 2 ^ (n + 1) + 1) 0 = (0, ((D + H : ℕ) : ℤ)) := by
          simp only [rowSite]; ext <;> omega
        rw [this, axis_y_mem]; omega
      · refine ⟨by omega, ?_⟩
        have hsite : rowSite (3 * 2 ^ (n + 1) + 1) H = ((H : ℤ), ((D + 0 : ℕ) : ℤ)) := by
          simp only [rowSite]; ext <;> omega
        rw [hsite, show 2 * D - 1 = D + (D - 1) by omega]
        exact (exact_copy_top hk (D - 1) (by omega) H 0).mpr (axis_x_mem.mpr (by omega))
      · refine ⟨by omega, ?_⟩
        have hsite : rowSite (3 * 2 ^ (n + 1) + 1) D = (((D + 0 : ℕ) : ℤ), (H : ℤ)) := by
          simp only [rowSite]; ext <;> omega
        rw [hsite, show 2 * D - 1 = D + (D - 1) by omega]
        exact (exact_copy_right hk (by omega) 0 H).mpr (axis_y_mem.mpr (by omega))
      · refine ⟨by omega, ?_⟩
        have : rowSite (3 * 2 ^ (n + 1) + 1) (D + H) = (((D + H : ℕ) : ℤ), 0) := by
          simp only [rowSite]; ext <;> omega
        rw [this, axis_x_mem]; omega
      · refine ⟨by omega, ?_⟩
        have hAv := (hA (2 * j) (by omega) (by omega)).2 ⟨j, by omega⟩
        have hmono := onAfter_mono (show D + H + 1 + 2 * j ≤ 2 * D - 1 by omega) hAv
        have hsite : rowSite (3 * 2 ^ (n + 1) + 1) (H + 2 * j) =
            (((H + 2 * j : ℕ) : ℤ), ((D - 2 * j : ℕ) : ℤ)) := by
          simp only [rowSite]; ext <;> omega
        rw [hsite]
        exact hmono
      · refine ⟨by omega, ?_⟩
        have hAv := (hA (2 * j) (by omega) (by omega)).2 ⟨j, by omega⟩
        have hmono := onAfter_mono (show D + H + 1 + 2 * j ≤ 2 * D - 1 by omega) hAv
        rw [← swap_mem_onAfter] at hmono
        have hsite : rowSite (3 * 2 ^ (n + 1) + 1) (D - 2 * j) =
            (((D - 2 * j : ℕ) : ℤ), ((H + 2 * j : ℕ) : ℤ)) := by
          simp only [rowSite]; ext <;> omega
        rw [hsite]
        exact hmono
  -- Decompose S into 3 disjoint finite sets and count!
  let S0 : Finset ℕ := {0, H, D, D + H}
  let I : Finset ℕ := Finset.Ico 1 (2 ^ (n - 1))
  let S1 : Finset ℕ := I.image (fun j => H + 2 * j)
  let S2 : Finset ℕ := I.image (fun j => D - 2 * j)
  have hpow2 : 2 * 2 ^ (n - 1) = 2 ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  have hSeq : S = S0 ∪ (S1 ∪ S2) := by
    ext x
    rw [hmemS]
    simp only [S0, S1, S2, I, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro (h | h | h | h | ⟨j, hj1, hj2, h⟩ | ⟨j, hj1, hj2, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl ⟨j, ⟨hj1, hj2⟩, h.symm⟩)
      · exact Or.inr (Or.inr ⟨j, ⟨hj1, hj2⟩, h.symm⟩)
    · rintro ((h | h | h | h) | ⟨j, ⟨hj1, hj2⟩, h⟩ | ⟨j, ⟨hj1, hj2⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj1, hj2, h.symm⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj1, hj2, h.symm⟩))))
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S1, S2, I, Finset.mem_image, Finset.mem_Ico] at hx1 hx2
    rcases hx1 with ⟨j1, ⟨_, _⟩, rfl⟩
    rcases hx2 with ⟨j2, ⟨_, _⟩, h⟩
    omega
  have hd0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx12
    simp only [S0, S1, S2, I, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_Ico] at hx0 hx12
    rcases hx12 with ⟨j, ⟨_, _⟩, rfl⟩ | ⟨j, ⟨_, _⟩, rfl⟩ <;> omega
  have hc0 : S0.card = 4 := by
    simp only [S0]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    simp
  have hc1 : S1.card = 2 ^ (n - 1) - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
    simp [I]
  have hc2 : S2.card = 2 ^ (n - 1) - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp [I]
    · intro a ha b hb hab
      simp only [I, Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
  rw [hSeq, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12, hc0, hc1, hc2]
  have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

/-! ### Module E: Part 3 — bit-parallel automata and a (2 ^ (n + 5) - 36) = 23 * 2 ^ n - 24 -/

def bitAndNot (a b : ℕ) : ℕ := (a ||| b) ^^^ b

def mux (cond t f : ℕ) : ℕ := (cond &&& t) ||| bitAndNot f cond

def exactOne6 (a b c d e f : ℕ) : ℕ :=
  let o1 := a
  let g1 := 0
  let g2 := g1 ||| (o1 &&& b)
  let o2 := o1 ^^^ b
  let g3 := g2 ||| (o2 &&& c)
  let o3 := o2 ^^^ c
  let g4 := g3 ||| (o3 &&& d)
  let o4 := o3 ^^^ d
  let g5 := g4 ||| (o4 &&& e)
  let o5 := o4 ^^^ e
  let g6 := g5 ||| (o5 &&& f)
  let o6 := o5 ^^^ f
  bitAndNot o6 g6

lemma testBit_bitAndNot (a b i : ℕ) :
    (bitAndNot a b).testBit i = (a.testBit i && !(b.testBit i)) := by
  simp only [bitAndNot, Nat.testBit_xor, Nat.testBit_lor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

lemma testBit_mux (cond t f i : ℕ) :
    (mux cond t f).testBit i = if cond.testBit i then t.testBit i else f.testBit i := by
  simp only [mux, testBit_bitAndNot, Nat.testBit_lor, Nat.testBit_land]
  cases cond.testBit i <;> cases t.testBit i <;> cases f.testBit i <;> rfl

lemma testBit_exactOne6 (a b c d e f i : ℕ) :
    (exactOne6 a b c d e f).testBit i =
      decide (([a.testBit i, b.testBit i, c.testBit i, d.testBit i, e.testBit i, f.testBit i].count true) = 1) := by
  simp only [exactOne6, testBit_bitAndNot, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor,
    Nat.zero_testBit]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;>
  cases d.testBit i <;> cases e.testBit i <;> cases f.testBit i <;> rfl

lemma card_filter_toFinset_of_nodup {l : List Site} (hl : l.Nodup) (on : Finset Site) :
    (l.toFinset.filter (· ∈ on)).card = (l.map (fun q => decide (q ∈ on))).count true := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    rw [List.nodup_cons] at hl
    have hnot : q ∉ qs.toFinset := by simpa [List.mem_toFinset] using hl.1
    rw [List.toFinset_cons, Finset.filter_insert, List.map_cons, List.count_cons]
    by_cases hq : q ∈ on
    · rw [if_pos hq, Finset.card_insert_of_notMem (by simp [hnot]), ih hl.2]
      simp [hq]
    · rw [if_neg hq, ih hl.2]
      simp [hq]

lemma neighbors_inter_card_eq (p : Site) (on : Finset Site) :
    (neighbors p ∩ on).card =
      ([decide ((p.1 + 1, p.2) ∈ on), decide ((p.1 - 1, p.2) ∈ on),
        decide ((p.1, p.2 + 1) ∈ on), decide ((p.1, p.2 - 1) ∈ on),
        decide ((p.1 + 1, p.2 - 1) ∈ on), decide ((p.1 - 1, p.2 + 1) ∈ on)].count true) := by
  let l : List Site :=
    [(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1),
     (p.1 + 1, p.2 - 1), (p.1 - 1, p.2 + 1)]
  have hnodup : l.Nodup := by
    rcases p with ⟨x, y⟩
    simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, not_or, not_and, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, not_false⟩⟩ <;>
      intro h <;> omega
  have hfin : l.toFinset = neighbors p := by
    ext q
    simp [l, neighbors]
  have hinter : neighbors p ∩ on = l.toFinset.filter (· ∈ on) := by
    rw [hfin]
    ext q
    simp
  rw [hinter, card_filter_toFinset_of_nodup hnodup on]
  rfl

def pow2Chunk : ℕ → ℕ → ℕ
  | 0, r => 2 ^ r
  | q + 1, r => 2 ^ 200 * pow2Chunk q r

def fastPow2 (n : ℕ) : ℕ := pow2Chunk (n / 200) (n % 200)

lemma pow2Chunk_eq (q r : ℕ) : pow2Chunk q r = 2 ^ (200 * q + r) := by
  induction q with
  | zero => simp [pow2Chunk]
  | succ q ih =>
    rw [pow2Chunk, ih, ← pow_add]
    congr 1; omega

lemma fastPow2_eq (n : ℕ) : fastPow2 n = 2 ^ n := by
  rw [fastPow2, pow2Chunk_eq, Nat.div_add_mod]

def fastShl (a b : ℕ) : ℕ := a * fastPow2 b

lemma fastShl_eq (a b : ℕ) : fastShl a b = a <<< b := by
  rw [fastShl, fastPow2_eq, Nat.shiftLeft_eq]

def fastShr (a b : ℕ) : ℕ := a / fastPow2 b

lemma fastShr_eq (a b : ℕ) : fastShr a b = a >>> b := by
  rw [fastShr, fastPow2_eq, Nat.shiftRight_eq_div_pow]

def fastTestBit (x i : ℕ) : Bool := (x / fastPow2 i) % 2 == 1

lemma fastTestBit_eq (x i : ℕ) : fastTestBit x i = x.testBit i := by
  rw [fastTestBit, fastPow2_eq, Nat.testBit_eq_decide_div_mod_eq]
  cases h : ((x / 2 ^ i) % 2 == 1) <;> simp_all

def rowBits (w : ℕ) : ℕ := fastPow2 w - 1

lemma testBit_rowBits (w i : ℕ) : (rowBits w).testBit i = decide (i < w) := by
  unfold rowBits
  rw [fastPow2_eq, Nat.testBit_two_pow_sub_one]

def maskRows (stride : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => maskRows stride f n ||| fastShl (f n) (stride * n)

lemma testBit_maskRows (stride : ℕ) (hstr : 0 < stride) (f : ℕ → ℕ)
    (hf : ∀ s i, (f s).testBit i = true → i < stride) :
    ∀ n i : ℕ, (maskRows stride f n).testBit i =
      if i / stride < n then (f (i / stride)).testBit (i % stride) else false := by
  intro n
  induction n with
  | zero =>
    intro i
    simp [maskRows]
  | succ n ih =>
    intro i
    simp only [maskRows, fastShl_eq, Nat.testBit_lor, ih, Nat.testBit_shiftLeft]
    by_cases hlt : i / stride < n
    · have h1 : ¬ (stride * n ≤ i) := by
        have hmul : i < n * stride := (Nat.div_lt_iff_lt_mul hstr).mp hlt
        rw [Nat.mul_comm] at hmul
        omega
      rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), decide_eq_false h1]
      simp
    · by_cases heq : i / stride = n
      · have hdm : stride * (i / stride) + i % stride = i := Nat.div_add_mod i stride
        rw [heq] at hdm
        have hle : stride * n ≤ i := by omega
        have hsub : i - stride * n = i % stride := by omega
        rw [if_neg hlt, if_pos (by omega), decide_eq_true hle, hsub, heq]
        simp
      · have hgt : n + 1 ≤ i / stride := by omega
        have hdm : stride * (i / stride) + i % stride = i := Nat.div_add_mod i stride
        have hge : stride * (n + 1) ≤ i := by
          have := Nat.mul_le_mul_left stride hgt
          omega
        have hsub : stride ≤ i - stride * n := by
          have : stride * (n + 1) = stride * n + stride := by ring
          omega
        have hf0 : (f n).testBit (i - stride * n) = false := by
          cases h : (f n).testBit (i - stride * n) with
          | false => rfl
          | true => exact absurd (hf n _ h) (by omega)
        rw [if_neg hlt, if_neg (by omega), hf0]
        simp

lemma maskRows_bound {stride rows : ℕ} (hstr : 0 < stride) (f : ℕ → ℕ)
    (hf : ∀ s i, (f s).testBit i = true → i < stride) {i : ℕ}
    (h : (maskRows stride f rows).testBit i = true) :
    i / stride < rows ∧ (f (i / stride)).testBit (i % stride) = true := by
  rw [testBit_maskRows stride hstr f hf] at h
  split_ifs at h with hlt
  exact ⟨hlt, h⟩

def checkTimeChain (f : ℕ → ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | _, [_] => true
  | t, a :: b :: rest => Nat.beq (f t a) b && checkTimeChain f (t + 1) (b :: rest)

lemma timeChain_getElem (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ)
    (hg : ∀ t, g (t + 1) = f (t + 1) (g t)) :
    ∀ (l : List ℕ) (t a k : ℕ) (hk : k < (a :: l).length),
      g t = a →
      checkTimeChain f (t + 1) (a :: l) = true →
      g (t + k) = (a :: l)[k] := by
  intro l
  induction l with
  | nil =>
    intro t a k hk ha _
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simpa using ha
  | cons b rest ih =>
    intro t a k hk ha hchk
    cases k with
    | zero => simpa using ha
    | succ k' =>
      simp only [checkTimeChain, Bool.and_eq_true, Nat.beq_eq] at hchk
      have hb : g (t + 1) = b := by rw [hg, ha, hchk.1]
      have hrec := ih (t + 1) b k' (by simp at hk ⊢; omega) hb hchk.2
      have hidx : t + (k' + 1) = t + 1 + k' := by omega
      rw [hidx]
      exact hrec

/-! #### E2: 32x32 bit-parallel wedge for level 28 (t = 0..31) -/

def wedgeIntMask : ℕ :=
  maskRows 34 (fun x => if x = 0 then 0 else fastShl (rowBits 31) 1) 32

def wedgeBndMask (t : ℕ) : ℕ :=
  maskRows 34 (fun x => if x = 0 then rowBits (min (t + 1) 32) else if x ≤ t then 1 else 0) 32

def wedgeStep (t st : ℕ) : ℕ :=
  ((st ||| exactOne6 (fastShr st 34) (fastShl st 34) (fastShr st 1) (fastShl st 1)
      (fastShr st 33) (fastShl st 33)) &&&
    wedgeIntMask) ||| wedgeBndMask t

def wedgeState : ℕ → ℕ
  | 0 => 1
  | t + 1 => wedgeStep (t + 1) (wedgeState t)

private lemma wedgeIntMask_row_bound (x i : ℕ)
    (h : (if x = 0 then 0 else fastShl (rowBits 31) 1).testBit i = true) : i < 34 := by
  split_ifs at h
  · simp at h
  · rw [fastShl_eq, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_rowBits,
      decide_eq_true_eq] at h
    omega

private lemma wedgeBndMask_row_bound (t x i : ℕ)
    (h : (if x = 0 then rowBits (min (t + 1) 32) else if x ≤ t then 1 else 0).testBit i = true) :
    i < 34 := by
  split_ifs at h
  · rw [testBit_rowBits, decide_eq_true_eq] at h
    omega
  · have : i = 0 := by
      cases i with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at h
    omega
  · simp at h

lemma testBit_wedgeIntMask (x y : ℕ) (hy : y < 34) :
    wedgeIntMask.testBit (34 * x + y) = decide (1 ≤ x ∧ x < 32 ∧ 1 ≤ y ∧ y < 32) := by
  unfold wedgeIntMask
  rw [testBit_maskRows 34 (by decide) _ wedgeIntMask_row_bound]
  have hdiv : (34 * x + y) / 34 = x := by omega
  have hmod : (34 * x + y) % 34 = y := by omega
  rw [hdiv, hmod]
  by_cases hx : x < 32
  · rw [if_pos hx]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [if_neg hx0, fastShl_eq, Nat.testBit_shiftLeft, testBit_rowBits]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  · rw [if_neg hx]
    simp [hx]

lemma testBit_wedgeBndMask (t x y : ℕ) (hy : y < 34) :
    (wedgeBndMask t).testBit (34 * x + y) =
      decide (x < 32 ∧ y < 32 ∧ ((x = 0 ∧ y ≤ t) ∨ (y = 0 ∧ x ≤ t))) := by
  unfold wedgeBndMask
  rw [testBit_maskRows 34 (by decide) _ (wedgeBndMask_row_bound t)]
  have hdiv : (34 * x + y) / 34 = x := by omega
  have hmod : (34 * x + y) % 34 = y := by omega
  rw [hdiv, hmod]
  by_cases hx : x < 32
  · rw [if_pos hx]
    by_cases hx0 : x = 0
    · subst hx0
      rw [if_pos rfl, testBit_rowBits]
      exact decide_eq_decide.mpr (by omega)
    · rw [if_neg hx0]
      by_cases hxt : x ≤ t
      · rw [if_pos hxt]
        cases y with
        | zero => simp [hx, hxt]
        | succ k => simp [hx0, Nat.testBit_succ]
      · rw [if_neg hxt]
        simp [hx0, hxt]
  · rw [if_neg hx]
    simp [hx]

lemma wedgeState_bound (t : ℕ) :
    ∀ i, (wedgeState t).testBit i = true → i / 34 < 32 ∧ i % 34 < 32 := by
  cases t with
  | zero =>
    intro i h
    have hi : i = 0 := by
      cases i with
      | zero => rfl
      | succ k => simp [wedgeState, Nat.testBit_succ] at h
    subst hi; decide
  | succ t =>
    intro i h
    simp only [wedgeState, wedgeStep, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true,
      Bool.and_eq_true] at h
    rcases h with ⟨_, hint⟩ | hbnd
    · obtain ⟨hdiv, hrow⟩ := maskRows_bound (by decide : 0 < 34) _ wedgeIntMask_row_bound hint
      refine ⟨hdiv, ?_⟩
      split_ifs at hrow
      · simp at hrow
      · rw [fastShl_eq, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_rowBits,
          decide_eq_true_eq] at hrow
        omega
    · obtain ⟨hdiv, hrow⟩ := maskRows_bound (by decide : 0 < 34) _ (wedgeBndMask_row_bound (t + 1)) hbnd
      refine ⟨hdiv, ?_⟩
      split_ifs at hrow
      · rw [testBit_rowBits, decide_eq_true_eq] at hrow
        omega
      · have : i % 34 = 0 := by
          cases hmod : i % 34 with
          | zero => rfl
          | succ k => rw [hmod] at hrow; simp [Nat.testBit_succ] at hrow
        omega
      · simp at hrow

lemma wedgeState_spec :
    ∀ t : ℕ, t ≤ 31 → ∀ x y : ℕ, x < 32 → y < 32 →
      (wedgeState t).testBit (34 * x + y) = decide (((x : ℤ), (y : ℤ)) ∈ onAfter t) := by
  intro t
  induction t with
  | zero =>
    intro _ x y hx hy
    simp only [wedgeState, onAfter, Finset.mem_singleton, Prod.mk.injEq]
    by_cases h0 : x = 0 ∧ y = 0
    · rcases h0 with ⟨rfl, rfl⟩; decide
    · have hpos : 0 < 34 * x + y := by omega
      cases hidx : 34 * x + y with
      | zero => omega
      | succ k =>
        simp only [Nat.testBit_succ]
        rw [show (1 : ℕ) / 2 = 0 by rfl, Nat.zero_testBit, decide_eq_false]
        intro ⟨hx0, hy0⟩; omega
  | succ t ih =>
    intro ht x y hx hy
    have ht' : t ≤ 31 := by omega
    simp only [wedgeState, wedgeStep, fastShl_eq, fastShr_eq, Nat.testBit_lor, Nat.testBit_land]
    rw [testBit_wedgeIntMask x y (by omega), testBit_wedgeBndMask (t + 1) x y (by omega)]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [Nat.cast_zero, axis_y_mem, hx, hy, true_and, and_true,
        Nat.not_le.mpr (by decide : 0 < 1), false_and, decide_false, Bool.and_false, Bool.false_or]
      exact decide_eq_decide.mpr (by omega)
    · by_cases hy0 : y = 0
      · subst hy0
        simp only [Nat.cast_zero, axis_x_mem, hx, hy, true_and, and_true,
          Nat.not_le.mpr (by decide : 0 < 1), and_false, decide_false,
          Bool.and_false, Bool.false_or]
        exact decide_eq_decide.mpr (by omega)
      · have hint : (1 ≤ x ∧ x < 32 ∧ 1 ≤ y ∧ y < 32) := by omega
        have hbnd : ¬ (x < 32 ∧ y < 32 ∧ ((x = 0 ∧ y ≤ t + 1) ∨ (y = 0 ∧ x ≤ t + 1))) := by omega
        rw [decide_eq_true hint, decide_eq_false hbnd, Bool.and_true, Bool.or_false]
        -- Helper: any bit at (a, b) with 0 ≤ a, 0 ≤ b matches onAfter t even if a = 32 or b = 32!
        have hbit : ∀ a b : ℕ, a ≤ 32 → b ≤ 32 →
            (if a < 32 ∧ b < 32 then (wedgeState t).testBit (34 * a + b) else false) =
              decide (((a : ℤ), (b : ℤ)) ∈ onAfter t) := by
          intro a b ha hb
          by_cases hab : a < 32 ∧ b < 32
          · rw [if_pos hab]
            exact ih ht' a b hab.1 hab.2
          · rw [if_neg hab]
            symm
            rw [decide_eq_false_iff_not]
            exact not_mem_onAfter_of_lt_hexNorm (by simp only [hexNorm]; omega)
        have hbd := wedgeState_bound t
        have hs1 : ((wedgeState t) >>> 34).testBit (34 * x + y) =
            decide ((((x + 1 : ℕ) : ℤ), (y : ℤ)) ∈ onAfter t) := by
          rw [Nat.testBit_shiftRight, show 34 + (34 * x + y) = 34 * (x + 1) + y by omega]
          by_cases hx31 : x + 1 < 32
          · exact ih ht' (x + 1) y hx31 hy
          · have h0 : (wedgeState t).testBit (34 * (x + 1) + y) = false := by
              cases h : (wedgeState t).testBit (34 * (x + 1) + y) with
              | false => rfl
              | true => have := hbd _ h; omega
            rw [h0]
            symm; rw [decide_eq_false_iff_not]
            exact not_mem_onAfter_of_lt_hexNorm (by simp only [hexNorm]; omega)
        have hs2 : ((wedgeState t) <<< 34).testBit (34 * x + y) =
            decide ((((x - 1 : ℕ) : ℤ), (y : ℤ)) ∈ onAfter t) := by
          rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
            show 34 * x + y - 34 = 34 * (x - 1) + y by omega]
          exact ih ht' (x - 1) y (by omega) hy
        have hs3 : ((wedgeState t) >>> 1).testBit (34 * x + y) =
            decide (((x : ℤ), ((y + 1 : ℕ) : ℤ)) ∈ onAfter t) := by
          rw [Nat.testBit_shiftRight, show 1 + (34 * x + y) = 34 * x + (y + 1) by omega]
          by_cases hy31 : y + 1 < 32
          · exact ih ht' x (y + 1) hx hy31
          · have h0 : (wedgeState t).testBit (34 * x + (y + 1)) = false := by
              cases h : (wedgeState t).testBit (34 * x + (y + 1)) with
              | false => rfl
              | true => have := hbd _ h; omega
            rw [h0]
            symm; rw [decide_eq_false_iff_not]
            exact not_mem_onAfter_of_lt_hexNorm (by simp only [hexNorm]; omega)
        have hs4 : ((wedgeState t) <<< 1).testBit (34 * x + y) =
            decide (((x : ℤ), ((y - 1 : ℕ) : ℤ)) ∈ onAfter t) := by
          rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
            show 34 * x + y - 1 = 34 * x + (y - 1) by omega]
          exact ih ht' x (y - 1) hx (by omega)
        have hs5 : ((wedgeState t) >>> 33).testBit (34 * x + y) =
            decide ((((x + 1 : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ)) ∈ onAfter t) := by
          rw [Nat.testBit_shiftRight, show 33 + (34 * x + y) = 34 * (x + 1) + (y - 1) by omega]
          by_cases hx31 : x + 1 < 32
          · exact ih ht' (x + 1) (y - 1) hx31 (by omega)
          · have h0 : (wedgeState t).testBit (34 * (x + 1) + (y - 1)) = false := by
              cases h : (wedgeState t).testBit (34 * (x + 1) + (y - 1)) with
              | false => rfl
              | true => have := hbd _ h; omega
            rw [h0]
            symm; rw [decide_eq_false_iff_not]
            exact not_mem_onAfter_of_lt_hexNorm (by simp only [hexNorm]; omega)
        have hs6 : ((wedgeState t) <<< 33).testBit (34 * x + y) =
            decide ((((x - 1 : ℕ) : ℤ), ((y + 1 : ℕ) : ℤ)) ∈ onAfter t) := by
          rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
            show 34 * x + y - 33 = 34 * (x - 1) + (y + 1) by omega]
          by_cases hy31 : y + 1 < 32
          · exact ih ht' (x - 1) (y + 1) (by omega) hy31
          · have h0 : (wedgeState t).testBit (34 * (x - 1) + (y + 1)) = false := by
              cases h : (wedgeState t).testBit (34 * (x - 1) + (y + 1)) with
              | false => rfl
              | true => have := hbd _ h; omega
            rw [h0]
            symm; rw [decide_eq_false_iff_not]
            exact not_mem_onAfter_of_lt_hexNorm (by simp only [hexNorm]; omega)
        rw [testBit_exactOne6, ih ht' x y hx hy, hs1, hs2, hs3, hs4, hs5, hs6]
        have hcast : ∀ a b : ℤ, ((x : ℤ) + 1, (y : ℤ)) = (((x + 1 : ℕ) : ℤ), (y : ℤ)) ∧
            ((x : ℤ) - 1, (y : ℤ)) = (((x - 1 : ℕ) : ℤ), (y : ℤ)) ∧
            ((x : ℤ), (y : ℤ) + 1) = ((x : ℤ), ((y + 1 : ℕ) : ℤ)) ∧
            ((x : ℤ), (y : ℤ) - 1) = ((x : ℤ), ((y - 1 : ℕ) : ℤ)) ∧
            ((x : ℤ) + 1, (y : ℤ) - 1) = (((x + 1 : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ)) ∧
            ((x : ℤ) - 1, (y : ℤ) + 1) = (((x - 1 : ℕ) : ℤ), ((y + 1 : ℕ) : ℤ)) := by
          intro _ _
          refine ⟨by ext <;> omega, by ext <;> omega, by ext <;> omega,
            by ext <;> omega, by ext <;> omega, by ext <;> omega⟩
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcast 0 0
        rw [← c1, ← c2, ← c3, ← c4, ← c5, ← c6,
          ← neighbors_inter_card_eq ((x : ℤ), (y : ℤ)) (onAfter t)]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact mem_onAfter_succ.symm

def wedgeTrace : List ℕ := [
  0x1,
  0x400000003,
  0x100000000400000007,
  0x4000000030000000140000000f,
  0x1000000004000000030000000140000001f,
  0x400000003000000004000000030000000540000003f,
  0x1000000004000000070000000140000001b0000000540000007f,
  0x4000000030000000140000000f0000000540000003b000000154000000ff,
  0x1000000004000000030000000140000000f0000000540000003b000000154000001ff,
  0x400000003000000004000000030000000140000000f0000000540000003b000000554000003ff,
  0x100000000400000007000000014000000030000000140000000f000000054000001bb000000554000007ff,
  0x4000000030000000140000000f0000000140000000b0000000140000000f000000554000003bb00000155400000fff,
  0x1000000004000000030000000140000001f0000000540000001b000000054000001ef000000554000003bb00000155400001fff,
  0x400000003000000004000000030000000540000003f0000000540000001b000000454000003ef000000554000003bb00000555400003fff,
  0x1000000004000000070000000140000001b0000000540000007f0000001540000019b000000454000007ef00000155400001bbb00000555400007fff,
  0x4000000030000000140000000f0000000540000003b000000154000000ff0000005540000039b00000145400000fef00000555400003bbb0000155540000ffff,
  0x1000000004000000030000000140000000f0000000540000003b000000154000000ff0000005540000039b00000145400000fef00000555400003bbb0000155540001ffff,
  0x400000003000000004000000030000000140000000f0000000540000003b000000154000000ff0000005540000039b00000145400000fef00000555400003bbb0000555540003ffff,
  0x100000000400000007000000014000000030000000140000000f0000000540000003b000000154000000ff0000005540000039b00000145400000fef0000055540001bbbb0000555540007ffff,
  0x4000000030000000140000000f0000000140000000b0000000140000000f0000000540000003b000000154000000ff0000005540000039b00000145400000fef0000555540003bbbb000155554000fffff,
  0x1000000004000000030000000140000001f0000000540000001b0000000540000000f0000000540000003b000000154000000ff0000005540000039b0000014540001efef0000555540003bbbb000155554001fffff,
  0x400000003000000004000000030000000540000003f0000000540000001b0000000540000002f0000000540000003b000000154000000ff0000005540000039b0000454540003efef0000555540003bbbb000555554003fffff,
  0x1000000004000000070000000140000001b0000000540000007f0000001540000001b0000000540000006f0000001540000003b000000154000000ff00000055400019b9b0000454540007efef000155554001bbbbb000555554007fffff,
  0x4000000030000000140000000f0000000540000003b000000154000000ff000000154000000db000000154000000ef000000154000000bb000000154000000ff0000555540003fb9b000145454000fefef000555554003bbbbb00155555400ffffff,
  0x1000000004000000030000000140000000f0000000540000003b000000154000001ff000000554000001db000000554000001ef000000554000001bb0000005540001feff0000555540003fb9b000145454000fefef000555554003bbbbb00155555401ffffff,
  0x400000003000000004000000030000000140000000f0000000540000003b000000554000003ff000000554000001db000000554000001ef000000554000001bb0000405540003feff0000555540003fb9b000145454000fefef000555554003bbbbb00555555403ffffff,
  0x100000000400000007000000014000000030000000140000000f000000054000001bb000000554000007ff000001554000001db000000554000001ef000000554000181bb0000405540007feff0001555540003fb9b000145454000fefef00055555401bbbbbb00555555407ffffff,
  0x4000000030000000140000000f0000000140000000b0000000140000000f000000554000003bb00000155400000fff00000155400000ddb000000554000001ef0000505540003c1bb000140554000ffeff000155554000bfb9b000145454000fefef00555555403bbbbbb0155555540fffffff,
  0x1000000004000000030000000140000001f0000000540000001b000000054000001ef000000554000003bb00000155400001fff00000555400001ddb0000055540001e1ef0000505540003e1bb000140554001ffeff000555554001bfb9b00054545401efefef00555555403bbbbbb0155555541fffffff,
  0x400000003000000004000000030000000540000003f0000000540000001b000000454000003ef000000554000003bb00000555400003fff00000555400001ddb0000455540003edef0000545540003f1bb000540554003ffeff000555554001bfb9b00454545403efefef00555555403bbbbbb0555555543fffffff,
  0x1000000004000000070000000140000001b0000000540000007f0000001540000019b000000454000007ef00000155400001bbb00000555400007fff00001555400019ddb0000455540007edef000155554001bf9bb000540554007ffeff001555554019bfb9b00454545407efefef0155555541bbbbbbb0555555547fffffff,
  0x4000000030000000140000000f0000000540000003b000000154000000ff0000005540000039b00000145400000fef00000555400003bbb0000155540000ffff00005555400039ddb000145554000fedef000555554003bf9bb00154055400fffeff005555554039bfb9b0145454540fefefef0555555543bbbbbbb155555554ffffffff
]

lemma wedgeTrace_ok : checkTimeChain wedgeStep 1 wedgeTrace = true := by
  rfl

lemma wedgeState_31_eq : wedgeState 31 = wedgeTrace[31]'(by decide) := by
  have h := timeChain_getElem wedgeStep wedgeState (fun _ => rfl)
    wedgeTrace.tail 0 1 31 (by decide) rfl wedgeTrace_ok
  rw [Nat.zero_add] at h
  exact h

def wedge31Val : ℕ := wedgeTrace[31]'(by decide)

lemma wedge31_row28_count :
    ((List.range 28).filter (fun x => wedge31Val.testBit (34 * x + (27 - x)))).length = 22 := by
  simp only [← fastTestBit_eq]
  decide

lemma wedge31_row28_blocked :
    (List.range 28).all (fun x =>
      wedge31Val.testBit (34 * x + (27 - x)) ||
      decide (2 ≤ ([wedge31Val.testBit (34 * (x + 1) + (27 - x)),
                    wedge31Val.testBit (34 * (x - 1) + (27 - x)),
                    wedge31Val.testBit (34 * x + (28 - x)),
                    wedge31Val.testBit (34 * x + (26 - x)),
                    wedge31Val.testBit (34 * (x + 1) + (26 - x)),
                    wedge31Val.testBit (34 * (x - 1) + (28 - x))].count true))) = true := by
  simp only [← fastTestBit_eq]
  decide

lemma row28_count_ge_aux {T t : ℕ} (hT : T = 31) (ht : T ≤ t) :
    ((Finset.range 28).filter (fun x => rowSite 28 x ∈ onAfter t)).card = 22 := by
  have hspec : ∀ x y : ℕ, x < 32 → y < 32 →
      wedge31Val.testBit (34 * x + y) = decide (((x : ℤ), (y : ℤ)) ∈ onAfter T) := by
    intro x y hx hy
    have h1 : wedge31Val = wedgeState T := by
      rw [hT, wedgeState_31_eq]; rfl
    rw [h1]
    exact wedgeState_spec T (by omega) x y hx hy
  have heq : (Finset.range 28).filter (fun x => rowSite 28 x ∈ onAfter t) =
      (Finset.range 28).filter (fun x => wedge31Val.testBit (34 * x + (27 - x)) = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hx => ?_
    have hsite : rowSite 28 x = ((x : ℤ), ((27 - x : ℕ) : ℤ)) := by
      simp only [rowSite]; ext <;> omega
    rw [hsite]
    have h31 := hspec x (27 - x) (by omega) (by omega)
    constructor
    · intro hmem
      cases hbit : wedge31Val.testBit (34 * x + (27 - x)) with
      | true => rfl
      | false =>
        exfalso
        have hoff : ((x : ℤ), ((27 - x : ℕ) : ℤ)) ∉ onAfter T := by
          rw [hbit] at h31
          exact of_decide_eq_false h31.symm
        have hx1 : 1 ≤ x := by
          by_contra hx0
          have hx0' : x = 0 := by omega
          subst hx0'
          exact hoff (axis_y_mem.mpr (by omega))
        have hx26 : x ≤ 26 := by
          by_contra hx27
          have hx27' : x = 27 := by omega
          subst hx27'
          exact hoff (axis_x_mem.mpr (by omega))
        have hall := List.all_eq_true.mp wedge31_row28_blocked x (List.mem_range.mpr hx)
        rw [hbit, Bool.false_or, decide_eq_true_eq] at hall
        have hcard : (neighbors ((x : ℤ), ((27 - x : ℕ) : ℤ)) ∩ onAfter T).card =
            ([wedge31Val.testBit (34 * (x + 1) + (27 - x)),
              wedge31Val.testBit (34 * (x - 1) + (27 - x)),
              wedge31Val.testBit (34 * x + (28 - x)),
              wedge31Val.testBit (34 * x + (26 - x)),
              wedge31Val.testBit (34 * (x + 1) + (26 - x)),
              wedge31Val.testBit (34 * (x - 1) + (28 - x))].count true) := by
          rw [neighbors_inter_card_eq]
          rw [hspec (x + 1) (27 - x) (by omega) (by omega)]
          rw [hspec (x - 1) (27 - x) (by omega) (by omega)]
          rw [hspec x (28 - x) (by omega) (by omega)]
          rw [hspec x (26 - x) (by omega) (by omega)]
          rw [hspec (x + 1) (26 - x) (by omega) (by omega)]
          rw [hspec (x - 1) (28 - x) (by omega) (by omega)]
          congr 1
          simp only [List.cons.injEq, and_true]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            exact decide_eq_decide.mpr (iff_of_eq (congrArg (· ∈ onAfter T) (by ext <;> omega)))
        exact perm_blocked hoff (by omega) t ht hmem
    · intro hbit
      rw [hbit] at h31
      exact onAfter_mono ht (of_decide_eq_true h31.symm)
  rw [heq]
  have hlist : ((Finset.range 28).filter
      (fun x => wedge31Val.testBit (34 * x + (27 - x)) = true)).card =
      ((List.range 28).filter (fun x => wedge31Val.testBit (34 * x + (27 - x)))).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
  rw [hlist, wedge31_row28_count]

lemma row28_count_ge_31 {t : ℕ} (ht : 31 ≤ t) :
    ((Finset.range 28).filter (fun x => rowSite 28 x ∈ onAfter t)).card = 22 :=
  row28_count_ge_aux rfl ht

lemma a_28_eq : a 28 = 22 := by
  unfold a
  have hgen : sampleGeneration 28 = 32 :=
    sampleGeneration_eq_of_bounds (k := 4) (by decide) (by decide)
  rw [hgen]
  exact row28_count_ge_31 le_rfl

/-! #### E3: 36x37 bit-parallel moving strip automaton for D = 64 and D >= 128 -/

def stripAllMask : ℕ :=
  maskRows 40 (fun _ => rowBits 37) 36

def diag0Mask (k : ℕ) : ℕ :=
  maskRows 40 (fun s => if k + 2 * s < 37 then fastShl 1 (k + 2 * s) else 0) 36

def diag1Mask (k : ℕ) : ℕ :=
  maskRows 40 (fun s => if 1 ≤ k + 2 * s ∧ k + 2 * s ≤ 37 then fastShl 1 (k + 2 * s - 1) else 0) 36

def validMask (k : ℕ) : ℕ :=
  maskRows 40 (fun s => rowBits (min (k + 2 * s + 1) 37)) 36

def wallKeepMask (t : ℕ) : ℕ :=
  maskRows 40 (fun s => rowBits (min (max s t) 37)) 36

def wallCornerMask (t : ℕ) : ℕ :=
  if t < 36 then fastShl 1 (40 * t + t) else 0

def freeStep (st : ℕ) : ℕ :=
  (fastShl st 41 ||| exactOne6 (fastShl st 82) st (fastShl st 42) (fastShl st 40)
      (fastShl st 81) (fastShl st 1)) &&&
    stripAllMask

def lateStep (k st : ℕ) : ℕ :=
  let c := fastShl st 41
  let m0 := diag0Mask k
  let m1 := diag1Mask k
  let n2 := st
  let n3 := fastShl st 42
  let n6 := fastShl st 1
  let n1 := mux m0 n3 (fastShl st 82)
  let n4 := mux m0 n2 (fastShl st 40)
  let n5 := mux m0 n6 (mux m1 c (fastShl st 81))
  (c ||| exactOne6 n1 n2 n3 n4 n5 n6) &&& validMask k

def applyWall (t st : ℕ) : ℕ :=
  (st &&& wallKeepMask t) ||| wallCornerMask t

def stripStep (D t st : ℕ) : ℕ :=
  let st1 := if D - t ≤ 37 then lateStep (D - t) st else freeStep st
  if t ≤ 36 then applyWall t st1 else st1

def stripState (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => stripStep D (t + 1) (stripState D t)

private lemma stripAll_rb (_ i : ℕ) (h : (rowBits 37).testBit i = true) : i < 40 := by
  rw [testBit_rowBits, decide_eq_true_eq] at h; omega

private lemma diag0_rb (k s i : ℕ)
    (h : (if k + 2 * s < 37 then fastShl 1 (k + 2 * s) else 0).testBit i = true) : i < 40 := by
  split_ifs at h with hlt
  · rw [fastShl_eq, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have : i - (k + 2 * s) = 0 := by
      cases hh : i - (k + 2 * s) with
      | zero => rfl
      | succ m => rw [hh] at h; simp [Nat.testBit_succ] at h
    omega
  · simp at h

private lemma diag1_rb (k s i : ℕ)
    (h : (if 1 ≤ k + 2 * s ∧ k + 2 * s ≤ 37 then fastShl 1 (k + 2 * s - 1) else 0).testBit i = true) :
    i < 40 := by
  split_ifs at h with hlt
  · rw [fastShl_eq, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have : i - (k + 2 * s - 1) = 0 := by
      cases hh : i - (k + 2 * s - 1) with
      | zero => rfl
      | succ m => rw [hh] at h; simp [Nat.testBit_succ] at h
    omega
  · simp at h

private lemma valid_rb (k s i : ℕ)
    (h : (rowBits (min (k + 2 * s + 1) 37)).testBit i = true) : i < 40 := by
  rw [testBit_rowBits, decide_eq_true_eq] at h; omega

private lemma wallKeep_rb (t s i : ℕ)
    (h : (rowBits (min (max s t) 37)).testBit i = true) : i < 40 := by
  rw [testBit_rowBits, decide_eq_true_eq] at h; omega

lemma testBit_one_shiftLeft (a b : ℕ) : (1 <<< a).testBit b = decide (b = a) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : b = a
  · subst h; simp
  · by_cases hle : a ≤ b
    · rw [decide_eq_true hle, Bool.true_and, decide_eq_false h]
      cases hm : b - a with
      | zero => omega
      | succ m => simp [Nat.testBit_succ]
    · rw [decide_eq_false hle, decide_eq_false h]; rfl

lemma testBit_stripAllMask (s r : ℕ) (hs : s < 36) (hr : r < 37) :
    stripAllMask.testBit (40 * s + r) = true := by
  unfold stripAllMask
  rw [testBit_maskRows 40 (by decide) _ stripAll_rb]
  have hdiv : (40 * s + r) / 40 = s := by omega
  have hmod : (40 * s + r) % 40 = r := by omega
  rw [hdiv, hmod, if_pos hs, testBit_rowBits, decide_eq_true hr]

lemma testBit_diag0Mask (k s r : ℕ) (hs : s < 36) (hr : r < 37) :
    (diag0Mask k).testBit (40 * s + r) = decide (r = k + 2 * s) := by
  unfold diag0Mask
  rw [testBit_maskRows 40 (by decide) _ (diag0_rb k)]
  have hdiv : (40 * s + r) / 40 = s := by omega
  have hmod : (40 * s + r) % 40 = r := by omega
  rw [hdiv, hmod, if_pos hs]
  split_ifs with hlt
  · rw [fastShl_eq]; exact testBit_one_shiftLeft (k + 2 * s) r
  · rw [Nat.zero_testBit, decide_eq_false (by omega)]

lemma testBit_diag1Mask (k s r : ℕ) (hs : s < 36) (hr : r < 37) :
    (diag1Mask k).testBit (40 * s + r) = decide (r + 1 = k + 2 * s) := by
  unfold diag1Mask
  rw [testBit_maskRows 40 (by decide) _ (diag1_rb k)]
  have hdiv : (40 * s + r) / 40 = s := by omega
  have hmod : (40 * s + r) % 40 = r := by omega
  rw [hdiv, hmod, if_pos hs]
  split_ifs with hlt
  · rw [fastShl_eq, testBit_one_shiftLeft]
    exact decide_eq_decide.mpr (by omega)
  · rw [Nat.zero_testBit, decide_eq_false (by omega)]

lemma testBit_validMask (k s r : ℕ) (hs : s < 36) (hr : r < 37) :
    (validMask k).testBit (40 * s + r) = decide (r ≤ k + 2 * s) := by
  unfold validMask
  rw [testBit_maskRows 40 (by decide) _ (valid_rb k)]
  have hdiv : (40 * s + r) / 40 = s := by omega
  have hmod : (40 * s + r) % 40 = r := by omega
  rw [hdiv, hmod, if_pos hs, testBit_rowBits]
  exact decide_eq_decide.mpr (by omega)

lemma testBit_wallKeepMask (t s r : ℕ) (hs : s < 36) (hr : r < 37) :
    (wallKeepMask t).testBit (40 * s + r) = decide (¬ (s ≤ r ∧ t ≤ r)) := by
  unfold wallKeepMask
  rw [testBit_maskRows 40 (by decide) _ (wallKeep_rb t)]
  have hdiv : (40 * s + r) / 40 = s := by omega
  have hmod : (40 * s + r) % 40 = r := by omega
  rw [hdiv, hmod, if_pos hs, testBit_rowBits]
  exact decide_eq_decide.mpr (by omega)

lemma testBit_wallCornerMask (t s r : ℕ) (hs : s < 36) (hr : r < 37) :
    (wallCornerMask t).testBit (40 * s + r) = decide (s = t ∧ r = s) := by
  unfold wallCornerMask
  split_ifs with ht
  · rw [fastShl_eq, testBit_one_shiftLeft]
    exact decide_eq_decide.mpr (by omega)
  · rw [Nat.zero_testBit, decide_eq_false (by omega)]

lemma testBit_shift_strip {st : ℕ} (hmask : ∀ i, st.testBit i = true → i / 40 < 36 ∧ i % 40 < 37)
    {s r ds dr : ℕ} (hs : s < 36) (hr : r < 37) (hds : ds ≤ 2) (hdr : dr ≤ 2) :
    (st <<< (40 * ds + dr)).testBit (40 * s + r) =
      if ds ≤ s ∧ dr ≤ r then st.testBit (40 * (s - ds) + (r - dr)) else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases hok : ds ≤ s ∧ dr ≤ r
  · rw [if_pos hok, decide_eq_true (by omega), Bool.true_and]
    congr 1
    omega
  · rw [if_neg hok]
    by_cases hle : 40 * ds + dr ≤ 40 * s + r
    · rw [decide_eq_true hle, Bool.true_and]
      -- Must have r < dr and ds < s, so subtraction lands in guard bits (mod 40 ≥ 38)
      cases hbit : st.testBit (40 * s + r - (40 * ds + dr)) with
      | false => rfl
      | true =>
        have hbd := hmask _ hbit
        have : (40 * s + r - (40 * ds + dr)) % 40 ≥ 38 := by omega
        omega
    · rw [decide_eq_false hle]; rfl

lemma stripState_bound (D t : ℕ) :
    ∀ i, (stripState D t).testBit i = true → i / 40 < 36 ∧ i % 40 < 37 := by
  cases t with
  | zero =>
    intro i h
    have hi : i = 0 := by
      cases i with
      | zero => rfl
      | succ m => simp [stripState, Nat.testBit_succ] at h
    subst hi; decide
  | succ t =>
    intro i h
    simp only [stripState, stripStep] at h
    have hst1 : ∀ st1 : ℕ, (∀ j, st1.testBit j = true → j / 40 < 36 ∧ j % 40 < 37) →
        (if t + 1 ≤ 36 then applyWall (t + 1) st1 else st1).testBit i = true →
        i / 40 < 36 ∧ i % 40 < 37 := by
      intro st1 h1 h2
      split_ifs at h2 with ht36
      · simp only [applyWall, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true,
          Bool.and_eq_true] at h2
        rcases h2 with ⟨ha, _⟩ | hc
        · exact h1 i ha
        · unfold wallCornerMask at hc
          split_ifs at hc with ht
          · rw [fastShl_eq, testBit_one_shiftLeft, decide_eq_true_eq] at hc
            subst hc
            have hdiv : (40 * (t + 1) + (t + 1)) / 40 = t + 1 := by
              rw [Nat.mul_add_div (by decide : 0 < 40), Nat.div_eq_of_lt (by omega)]
            have hmod : (40 * (t + 1) + (t + 1)) % 40 = t + 1 := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            omega
          · simp at hc
      · exact h1 i h2
    apply hst1 _ _ h
    intro j hj
    split_ifs at hj with hlate
    · simp only [lateStep, Nat.testBit_land, Bool.and_eq_true] at hj
      obtain ⟨hdiv, hrow⟩ := maskRows_bound (by decide : 0 < 40) _ (valid_rb (D - (t + 1))) hj.2
      rw [testBit_rowBits, decide_eq_true_eq] at hrow
      omega
    · simp only [freeStep, Nat.testBit_land, Bool.and_eq_true] at hj
      obtain ⟨hdiv, hrow⟩ := maskRows_bound (by decide : 0 < 40) _ stripAll_rb hj.2
      rw [testBit_rowBits, decide_eq_true_eq] at hrow
      omega

abbrev extOn (D t : ℕ) (p : Site) : Prop := D ≤ hexNorm p ∧ p ∈ onAfter (D + t)

lemma extOn_swap (D t : ℕ) (x y : ℤ) : extOn D t (y, x) ↔ extOn D t (x, y) := by
  simp only [extOn, hexNorm, swap_mem_onAfter]
  have : max y.natAbs (max x.natAbs (y + x).natAbs) = max x.natAbs (max y.natAbs (x + y).natAbs) := by
    omega
  rw [this]

lemma stripState_spec {k : ℕ} (hk : 6 ≤ k) :
    ∀ t : ℕ, t < 2 ^ k →
      ∀ s r : ℕ, s < 36 → r < 37 →
        (t : ℤ) - (s : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) + (s : ℤ) - (r : ℤ) →
        (stripState (2 ^ k) t).testBit (40 * s + r) =
          decide (extOn (2 ^ k) t ((t : ℤ) - (s : ℤ), ((2 ^ k : ℕ) : ℤ) + (s : ℤ) - (r : ℤ))) := by
  set D := 2 ^ k
  have hk1 : 1 ≤ k := by omega
  have hD64 : 64 ≤ D := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simpa [D] using this
  intro t
  induction t with
  | zero =>
    intro _ s r hs hr hle
    simp only [stripState]
    by_cases h0 : s = 0 ∧ r = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [Nat.cast_zero, sub_zero, add_zero, Nat.mul_zero]
      have hhex : hexNorm ((0 : ℤ), (D : ℤ)) = D := by simp only [hexNorm]; omega
      have hon : ((0 : ℤ), (D : ℤ)) ∈ onAfter D := axis_y_mem.mpr le_rfl
      have : extOn D 0 ((0 : ℤ), (D : ℤ)) := ⟨by omega, hon⟩
      rw [decide_eq_true this]
      rfl
    · have hbit : (1 : ℕ).testBit (40 * s + r) = false := by
        cases hidx : 40 * s + r with
        | zero => omega
        | succ m => simp [Nat.testBit_succ]
      rw [hbit]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hge, hmem⟩
      simp only [Nat.cast_zero, zero_sub, Nat.add_zero] at hge hmem
      have hle' := hexNorm_le_of_mem hmem
      have heq : hexNorm (-(s : ℤ), (D : ℤ) + (s : ℤ) - (r : ℤ)) = D := by omega
      have hc := ((shell_freeze hk1 heq).mp hmem).2
      simp only [cornerSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hc
      omega
  | succ t ih =>
    intro ht s r hs hr hle
    have ht' : t < D := by omega
    set x : ℤ := ((t + 1 : ℕ) : ℤ) - (s : ℤ)
    set y : ℤ := (D : ℤ) + (s : ℤ) - (r : ℤ)
    have hxy : x ≤ y := hle
    -- Check hexNorm (x, y) ≤ D iff s ≤ r ∧ t + 1 ≤ r
    have hnorm_iff : hexNorm (x, y) ≤ D ↔ s ≤ r ∧ t + 1 ≤ r := by
      simp only [hexNorm, x, y]
      omega
    -- First handle the case hexNorm (x, y) ≤ D (wall region, which requires t + 1 ≤ 36!)
    by_cases hwall : s ≤ r ∧ t + 1 ≤ r
    · have ht36 : t + 1 ≤ 36 := by omega
      simp only [stripState, stripStep, if_pos ht36, applyWall, Nat.testBit_lor, Nat.testBit_land]
      rw [testBit_wallKeepMask (t + 1) s r hs hr, testBit_wallCornerMask (t + 1) s r hs hr]
      rw [decide_eq_false (not_not.mpr hwall), Bool.and_false, Bool.false_or]
      apply decide_eq_decide.mpr
      by_cases hlt : hexNorm (x, y) < D
      · have hne : ¬ (s = t + 1 ∧ r = s) := by
          intro ⟨h1, h2⟩
          have : hexNorm (x, y) = D := by simp only [hexNorm, x, y]; omega
          omega
        simp only [extOn, hne, false_iff, not_and]
        intro hge; omega
      · have heq : hexNorm (x, y) = D := by omega
        simp only [extOn, heq, le_refl, true_and, shell_freeze hk1 heq]
        simp only [cornerSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, x, y]
        omega
    · -- Exterior region: hexNorm (x, y) > D!
      have hgtD : D < hexNorm (x, y) := by omega
      -- In this region, applyWall (if triggered) is the identity at (s, r)!
      have hwall_noop : ∀ st1 : ℕ,
          (if t + 1 ≤ 36 then applyWall (t + 1) st1 else st1).testBit (40 * s + r) =
            st1.testBit (40 * s + r) := by
        intro st1
        split_ifs with ht36
        · simp only [applyWall, Nat.testBit_lor, Nat.testBit_land]
          rw [testBit_wallKeepMask (t + 1) s r hs hr, testBit_wallCornerMask (t + 1) s r hs hr]
          rw [decide_eq_true hwall, decide_eq_false (by omega), Bool.and_true, Bool.or_false]
        · rfl
      simp only [stripState, stripStep]
      rw [hwall_noop]
      -- Helper: for any offset (ds, dr) with ds ≤ 2, dr ≤ 2, shifted bit matches extOn D t at (t - (s - ds), D + (s - ds) - (r - dr))
      -- whenever the target site (x', y') satisfies x' ≤ y'!
      have hbd := stripState_bound D t
      have hshift_eq : ∀ ds dr : ℕ, ds ≤ 2 → dr ≤ 2 →
          (t : ℤ) - ((s : ℤ) - (ds : ℤ)) ≤ (D : ℤ) + ((s : ℤ) - (ds : ℤ)) - ((r : ℤ) - (dr : ℤ)) →
          ((stripState D t) <<< (40 * ds + dr)).testBit (40 * s + r) =
            decide (extOn D t ((t : ℤ) - ((s : ℤ) - (ds : ℤ)),
              (D : ℤ) + ((s : ℤ) - (ds : ℤ)) - ((r : ℤ) - (dr : ℤ)))) := by
        intro ds dr hds hdr hle'
        rw [testBit_shift_strip hbd hs hr hds hdr]
        by_cases hok : ds ≤ s ∧ dr ≤ r
        · rw [if_pos hok]
          have hih := ih ht' (s - ds) (r - dr) (by omega) (by omega) (by omega)
          have hsite : ((t : ℤ) - ((s : ℤ) - (ds : ℤ)),
              (D : ℤ) + ((s : ℤ) - (ds : ℤ)) - ((r : ℤ) - (dr : ℤ))) =
              ((t : ℤ) - ((s - ds : ℕ) : ℤ),
              (D : ℤ) + ((s - ds : ℕ) : ℤ) - ((r - dr : ℕ) : ℤ)) := by
            ext <;> omega
          rw [hsite]
          exact hih
        · rw [if_neg hok]
          symm
          rw [decide_eq_false_iff_not]
          intro ⟨hge', hmem'⟩
          set px : ℤ := (t : ℤ) - ((s : ℤ) - (ds : ℤ))
          set py : ℤ := (D : ℤ) + ((s : ℤ) - (ds : ℤ)) - ((r : ℤ) - (dr : ℤ))
          -- Either ds > s (so px ≥ t + 1 and px ≤ py) or dr > r (so px + py ≥ D + t + 1)
          by_cases hgt' : D < hexNorm (px, py)
          · obtain ⟨c, hc, hcle⟩ := exterior_cone hk1 t (px, py) hgt' hmem'
            by_cases hds' : s < ds
            · have := cornerDist_ge_of_le (D := D) (t := t + 1) (p := (px, py)) hc (by omega) hle'
              omega
            · have hdr' : r < dr := by omega
              have := cornerDist_ge_of_sum (D := D) (t := t + 1) (p := (px, py)) hc (by omega)
              omega
          · have heq' : hexNorm (px, py) = D := by omega
            have hc := ((shell_freeze hk1 heq').mp hmem').2
            simp only [cornerSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
              px, py] at hc
            omega
      -- Helper: for any neighbor q of (x, y), q ∈ onAfter (D + t) ↔ extOn D t q
      have hnb_ext : ∀ q : Site, q ∈ neighbors (x, y) → (q ∈ onAfter (D + t) ↔ extOn D t q) := by
        intro q hq
        have hqp : (x, y) ∈ neighbors q := neighbors_symm.mp hq
        have hdiff := hexNorm_neighbor_le hqp
        simp only [extOn]
        exact ⟨fun hm => ⟨by omega, hm⟩, fun h => h.2⟩
      -- Also for (x, y) itself: (x, y) ∈ onAfter (D + t) ↔ extOn D t (x, y)
      have hself_ext : (x, y) ∈ onAfter (D + t) ↔ extOn D t (x, y) := by
        simp only [extOn]; exact ⟨fun hm => ⟨by omega, hm⟩, fun h => h.2⟩
      -- Evaluate c = (st <<< 41)
      have hc_eq : ((stripState D t) <<< 41).testBit (40 * s + r) =
          decide ((x, y) ∈ onAfter (D + t)) := by
        have h := hshift_eq 1 1 (by decide) (by decide) (by omega)
        have hsite : ((t : ℤ) - ((s : ℤ) - (1 : ℕ)),
            (D : ℤ) + ((s : ℤ) - (1 : ℕ)) - ((r : ℤ) - (1 : ℕ))) = (x, y) := by
          ext <;> simp only [x, y] <;> omega
        rw [hsite] at h
        rw [h, decide_eq_decide.mpr hself_ext.symm]
      -- Evaluate n2 = st, n3 = st <<< 42, n6 = st <<< 1 (never reflected!)
      have hn2_eq : (stripState D t).testBit (40 * s + r) =
          decide ((x - 1, y) ∈ onAfter (D + t)) := by
        have h := hshift_eq 0 0 (by decide) (by decide) (by omega)
        have hsite : ((t : ℤ) - ((s : ℤ) - (0 : ℕ)),
            (D : ℤ) + ((s : ℤ) - (0 : ℕ)) - ((r : ℤ) - (0 : ℕ))) = (x - 1, y) := by
          ext <;> simp only [x, y] <;> omega
        rw [hsite] at h
        have hnb : (x - 1, y) ∈ neighbors (x, y) := by
          simp [neighbors]
        simpa only [Nat.mul_zero, Nat.add_zero, Nat.shiftLeft_zero] using
          h.trans (decide_eq_decide.mpr (hnb_ext _ hnb).symm)
      have hn3_eq : ((stripState D t) <<< 42).testBit (40 * s + r) =
          decide ((x, y + 1) ∈ onAfter (D + t)) := by
        have h := hshift_eq 1 2 (by decide) (by decide) (by omega)
        have hsite : ((t : ℤ) - ((s : ℤ) - (1 : ℕ)),
            (D : ℤ) + ((s : ℤ) - (1 : ℕ)) - ((r : ℤ) - (2 : ℕ))) = (x, y + 1) := by
          ext <;> simp only [x, y] <;> omega
        rw [hsite] at h
        have hnb : (x, y + 1) ∈ neighbors (x, y) := by simp [neighbors]
        exact h.trans (decide_eq_decide.mpr (hnb_ext _ hnb).symm)
      have hn6_eq : ((stripState D t) <<< 1).testBit (40 * s + r) =
          decide ((x - 1, y + 1) ∈ onAfter (D + t)) := by
        have h := hshift_eq 0 1 (by decide) (by decide) (by omega)
        have hsite : ((t : ℤ) - ((s : ℤ) - (0 : ℕ)),
            (D : ℤ) + ((s : ℤ) - (0 : ℕ)) - ((r : ℤ) - (1 : ℕ))) = (x - 1, y + 1) := by
          ext <;> simp only [x, y] <;> omega
        rw [hsite] at h
        have hnb : (x - 1, y + 1) ∈ neighbors (x, y) := by simp [neighbors]
        exact h.trans (decide_eq_decide.mpr (hnb_ext _ hnb).symm)
      -- Split on whether D - (t + 1) ≤ 37 (lateStep vs freeStep)
      split_ifs with hlate
      · -- lateStep (D - (t + 1))
        set k0 := D - (t + 1)
        have hdiff : y - x = (k0 : ℤ) + 2 * (s : ℤ) - (r : ℤ) := by
          simp only [x, y, k0]; omega
        have hvalid : r ≤ k0 + 2 * s := by omega
        simp only [lateStep, fastShl_eq, Nat.testBit_land, Nat.testBit_lor, testBit_exactOne6,
          testBit_mux]
        rw [testBit_validMask k0 s r hs hr, decide_eq_true hvalid, Bool.and_true]
        rw [testBit_diag0Mask k0 s r hs hr, testBit_diag1Mask k0 s r hs hr]
        have hn1_eq : (if decide (r = k0 + 2 * s) then ((stripState D t) <<< 42).testBit (40 * s + r)
            else ((stripState D t) <<< 82).testBit (40 * s + r)) =
            decide ((x + 1, y) ∈ onAfter (D + t)) := by
          by_cases hd0 : r = k0 + 2 * s
          · rw [decide_eq_true hd0, if_pos rfl, hn3_eq]
            have hxy0 : x = y := by omega
            exact decide_eq_decide.mpr (by rw [hxy0, swap_mem_onAfter])
          · rw [decide_eq_false hd0, if_neg Bool.false_ne_true]
            have h := hshift_eq 2 2 (by decide) (by decide) (by omega)
            have hsite : ((t : ℤ) - ((s : ℤ) - (2 : ℕ)),
                (D : ℤ) + ((s : ℤ) - (2 : ℕ)) - ((r : ℤ) - (2 : ℕ))) = (x + 1, y) := by
              ext <;> simp only [x, y] <;> omega
            rw [hsite] at h
            have hnb : (x + 1, y) ∈ neighbors (x, y) := by simp [neighbors]
            exact h.trans (decide_eq_decide.mpr (hnb_ext _ hnb).symm)
        have hn4_eq : (if decide (r = k0 + 2 * s) then (stripState D t).testBit (40 * s + r)
            else ((stripState D t) <<< 40).testBit (40 * s + r)) =
            decide ((x, y - 1) ∈ onAfter (D + t)) := by
          by_cases hd0 : r = k0 + 2 * s
          · rw [decide_eq_true hd0, if_pos rfl, hn2_eq]
            have hxy0 : x = y := by omega
            exact decide_eq_decide.mpr (by rw [hxy0, swap_mem_onAfter])
          · rw [decide_eq_false hd0, if_neg Bool.false_ne_true]
            have h := hshift_eq 1 0 (by decide) (by decide) (by omega)
            have hsite : ((t : ℤ) - ((s : ℤ) - (1 : ℕ)),
                (D : ℤ) + ((s : ℤ) - (1 : ℕ)) - ((r : ℤ) - (0 : ℕ))) = (x, y - 1) := by
              ext <;> simp only [x, y] <;> omega
            rw [hsite] at h
            have hnb : (x, y - 1) ∈ neighbors (x, y) := by simp [neighbors]
            exact h.trans (decide_eq_decide.mpr (hnb_ext _ hnb).symm)
        have hn5_eq : (if decide (r = k0 + 2 * s) then ((stripState D t) <<< 1).testBit (40 * s + r)
            else if decide (r + 1 = k0 + 2 * s) then ((stripState D t) <<< 41).testBit (40 * s + r)
            else ((stripState D t) <<< 81).testBit (40 * s + r)) =
            decide ((x + 1, y - 1) ∈ onAfter (D + t)) := by
          by_cases hd0 : r = k0 + 2 * s
          · rw [decide_eq_true hd0, if_pos rfl, hn6_eq]
            have hxy0 : x = y := by omega
            exact decide_eq_decide.mpr (by rw [hxy0, swap_mem_onAfter])
          · rw [decide_eq_false hd0, if_neg Bool.false_ne_true]
            by_cases hd1 : r + 1 = k0 + 2 * s
            · rw [decide_eq_true hd1, if_pos rfl, hc_eq]
              have hxy1 : y = x + 1 := by omega
              exact decide_eq_decide.mpr (by
                rw [show (x + 1, y - 1) = (y, x) by ext <;> omega, swap_mem_onAfter])
            · rw [decide_eq_false hd1, if_neg Bool.false_ne_true]
              have h := hshift_eq 2 1 (by decide) (by decide) (by omega)
              have hsite : ((t : ℤ) - ((s : ℤ) - (2 : ℕ)),
                  (D : ℤ) + ((s : ℤ) - (2 : ℕ)) - ((r : ℤ) - (1 : ℕ))) = (x + 1, y - 1) := by
                ext <;> simp only [x, y] <;> omega
              rw [hsite] at h
              have hnb : (x + 1, y - 1) ∈ neighbors (x, y) := by simp [neighbors]
              exact h.trans (decide_eq_decide.mpr (hnb_ext _ hnb).symm)
        rw [hn1_eq, hn4_eq, hn5_eq, hc_eq, hn2_eq, hn3_eq, hn6_eq]
        rw [← neighbors_inter_card_eq (x, y) (onAfter (D + t))]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq, extOn, show D ≤ hexNorm (x, y) by omega,
          true_and]
        rw [show D + (t + 1) = (D + t) + 1 by omega]
        exact mem_onAfter_succ.symm
      · -- freeStep: D - (t + 1) ≥ 38, so y - x ≥ 2 ALWAYS!
        simp only [freeStep, fastShl_eq, Nat.testBit_land, Nat.testBit_lor, testBit_exactOne6]
        rw [testBit_stripAllMask s r hs hr, Bool.and_true]
        have hn1_eq : ((stripState D t) <<< 82).testBit (40 * s + r) =
            decide ((x + 1, y) ∈ onAfter (D + t)) := by
          have h := hshift_eq 2 2 (by decide) (by decide) (by omega)
          have hsite : ((t : ℤ) - ((s : ℤ) - (2 : ℕ)),
              (D : ℤ) + ((s : ℤ) - (2 : ℕ)) - ((r : ℤ) - (2 : ℕ))) = (x + 1, y) := by
            ext <;> simp only [x, y] <;> omega
          rw [hsite] at h
          have hnb : (x + 1, y) ∈ neighbors (x, y) := by simp [neighbors]
          exact h.trans (decide_eq_decide.mpr (hnb_ext _ hnb).symm)
        have hn4_eq : ((stripState D t) <<< 40).testBit (40 * s + r) =
            decide ((x, y - 1) ∈ onAfter (D + t)) := by
          have h := hshift_eq 1 0 (by decide) (by decide) (by omega)
          have hsite : ((t : ℤ) - ((s : ℤ) - (1 : ℕ)),
              (D : ℤ) + ((s : ℤ) - (1 : ℕ)) - ((r : ℤ) - (0 : ℕ))) = (x, y - 1) := by
            ext <;> simp only [x, y] <;> omega
          rw [hsite] at h
          have hnb : (x, y - 1) ∈ neighbors (x, y) := by simp [neighbors]
          exact h.trans (decide_eq_decide.mpr (hnb_ext _ hnb).symm)
        have hn5_eq : ((stripState D t) <<< 81).testBit (40 * s + r) =
            decide ((x + 1, y - 1) ∈ onAfter (D + t)) := by
          have h := hshift_eq 2 1 (by decide) (by decide) (by omega)
          have hsite : ((t : ℤ) - ((s : ℤ) - (2 : ℕ)),
              (D : ℤ) + ((s : ℤ) - (2 : ℕ)) - ((r : ℤ) - (1 : ℕ))) = (x + 1, y - 1) := by
            ext <;> simp only [x, y] <;> omega
          rw [hsite] at h
          have hnb : (x + 1, y - 1) ∈ neighbors (x, y) := by simp [neighbors]
          exact h.trans (decide_eq_decide.mpr (hnb_ext _ hnb).symm)
        rw [hc_eq, hn1_eq, hn2_eq, hn3_eq, hn4_eq, hn5_eq, hn6_eq]
        rw [← neighbors_inter_card_eq (x, y) (onAfter (D + t))]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq, extOn, show D ≤ hexNorm (x, y) by omega,
          true_and]
        rw [show D + (t + 1) = (D + t) + 1 by omega]
        exact mem_onAfter_succ.symm

/-! #### E4: Kernel verification of period 64 and half-gap count 12 (gap = 24) -/

def earlyState : ℕ → ℕ
  | 0 => 1
  | t + 1 => applyWall (t + 1) (freeStep (earlyState t))

def st37 : ℕ := freeStep (earlyState 36)

def lateRun : ℕ → ℕ → ℕ
  | 0, st => st
  | j + 1, st => lateStep (38 - (j + 1)) (lateRun j st)

def stFin : ℕ := lateRun 37 ((freeStep^[53]) st37)

def earlyTrace : List ℕ := [
  0x1,
  0x200000000030000000001,
  0xc0000000004000000000700000000020000000003,
  0x28000000001c000000000a000000000f000000000500000000070000000005,
  0xf0000000005000000000380000000014000000001f000000000a000000000e000000000a000000000f,
  0x22000000001f000000000a00000000070000000002a000000003f0000000015000000001c0000000014000000001f0000000011,
  0xcc0000000044000000003f0000000015000000000ec0000000054000000007f000000002a000000003b000000002a000000003f00000000220000000033,
  0x2a800000001fc000000008a000000007f000000002a800000001dc00000000aa00000000ff000000005500000000770000000055000000007f0000000045000000007f0000000055,
  0xff0000000055000000003f8000000011400000000fe0000000055000000003b8000000015400000001ff00000000aa00000000ee00000000aa00000000fe000000008a00000000fe00000000aa00000000ff,
  0x20200000001ff00000000aa000000007f0000000022800000001fc00000000aa0000000077000000002aa00000003ff000000015500000001dc000000015400000001fc000000011400000001fc000000015400000001ff0000000101,
  0xc0c000000040400000003ff000000015500000000fe0000000045000000003f8000000015400000000eec000000055400000007ff00000002aa00000003bb00000002a800000003f8000000022800000003f800000002aa00000003ff00000002020000000303,
  0x28280000001c3c000000080a00000007ff00000002aa00000001fd000000008a000000007f000000002aa80000001ddc0000000aaa0000000fff00000005550000000777000000055500000007f0000000045000000007f4000000055400000007ff0000000405000000070f0000000505,
  0xf0f000000050500000003cf800000010140000000fff000000055500000003fb000000011500000000fef000000055500000003bb800000015540000001fff0000000aaa0000000eee0000000aaa0000000fef00000008a80000000fec0000000aaa0000000fff000000080a0000000f3e0000000a0a0000000f0f,
  0x22220000001f3f0000000aaa00000007ff0000000202a0000001fff0000000aaa00000007f6000000022a20000001fdf0000000aaa000000077700000002aaa0000003fff00000015550000001ddc00000015540000001fdf00000011510000001fd800000015540000001fff00000010150000001ffc00000015540000001f3f0000001111,
  0xcccc00000044440000003e7f00000015550000000ffec00000040540000003fff00000015550000000fecc00000045440000003fbf00000015550000000eeec00000055540000007fff0000002aaa0000003bbb0000002aaa0000003fbf00000022a20000003fb30000002aaa0000003fff000000202a0000003ffb0000002aaa0000003e7f00000022220000003333,
  0x2aaa8000001fffc000000888a0000007cff0000002aaa8000001ffdc00000080aa0000007fff0000002aaa8000001fd9c0000008a8a0000007f7f0000002aaa8000001dddc000000aaaa000000ffff0000005555000000777700000055550000007f7f00000045450000007f6700000055550000007fff00000040550000007ff700000055550000007cff00000044450000007fff0000005555,
  0xffff00000055550000003fff80000011114000000f9fe00000055550000003ffb80000010154000000fffe00000055550000003fb380000011514000000fefe00000055550000003bbb80000015554000001ffff000000aaaa000000eeee000000aaaa000000fefe0000008a8a000000fece000000aaaa000000fffe00000080aa000000ffee000000aaaa000000f9fe000000888a000000fffe000000aaaa000000ffff,
  0x20002000001ffff000000aaaa0000007fff00000022228000001f3fc000000aaaa0000007ff7000000202a8000001fffc000000aaaa0000007f6700000022a28000001fdfc000000aaaa00000077770000002aaaa000003ffff0000015555000001dddc0000015554000001fdfc0000011514000001fd9c0000015554000001fffc0000010154000001ffdc0000015554000001f3fc0000011114000001fffc0000015554000001ffff0000010001,
  0x40004000003ffff0000015555000000fffe00000044450000003e7f80000015554000000ffee00000040550000003fff80000015554000000fece00000045450000003fbf80000015554000000eeeec0000055554000007ffff000002aaaa000003bbbb000002aaa8000003fbf80000022a28000003fb38000002aaa8000003fff800000202a8000003ffb8000002aaa8000003e7f80000022228000003fff8000002aaaa000003ffff00000200020000030003,
  0x7ffff000002aaaa000001fffd000000888a0000007cff0000002aaa8000001ffdc00000080aa0000007fff0000002aaa8000001fd9c0000008a8a0000007f7f0000002aaaa800001ddddc00000aaaaa00000fffff000005555500000777770000055555000007f7f00000045450000007f6700000055550000007fff00000040550000007ff700000055550000007cff00000044450000007fff40000055554000007ffff0000040005000007000f0000050005,
  0x55555000003fffb0000011115000000f9fe00000055550000003ffb80000010154000000fffe00000055550000003fb380000011514000000fefef0000055555000003bbbb8000015555400001fffff00000aaaaa00000eeeee00000aaaaa00000fefef000008a8a000000fece000000aaaa000000fffe00000080aa000000ffee000000aaaa000000f9fe000000888a800000fffec00000aaaaa00000fffff000008000a00000f003e00000a000a00000f000f,
  0x7fff6000002222a000001f3fd000000aaaa0000007ff7000000202a8000001fffc000000aaaa0000007f6700000022a2a200001fdfdf00000aaaaa0000077777000002aaaaa00003fffff000015555500001ddddc000015555400001fdfdf000011515100001fd9c0000015554000001fffc0000010154000001ffdc0000015554000001f3fd0000011115000001fffd8000015555400001fffff000010001500001f00fc000015005400001f003f0000110011,
  0x44454000003e7fb0000015555000000ffee00000040550000003fff80000015554000000fececc000045454400003fbfbf000015555500000eeeeec000055555400007fffff00002aaaaa00003bbbbb00002aaaaa00003fbfbf000022a2a200003fb3b300002aaa8000003fff800000202a8000003ffb8000002aaaa000003e7fb000002222a000003fffb000002aaaaa00003fffff000020002a00003f03fb00002a00aa00003e007f00002200220000330033,
  0x7cff7000002aaaa000001ffdd00000080aa0000007fff0000002aaaaa80001fd9dfc00008a8a8a00007f7f7f00002aaaaa80001dddddc0000aaaaaa0000ffffff00005555550000777777000055555500007f7f7f000045454500007f677f000055555500007fff00000040550000007ff740000055554000007cff70000044455000007fff6c000055555400007fffff000040005500007f0ff7000055055500007c00ff000044004500007f00ff0000550055,
  0x55555000003ffbb0000010155000000fffeff000055555500003fb3bf800011515140000fefefe000055555500003bbbbb800015555540001ffffff0000aaaaaa0000eeeeee0000aaaaaa0000fefefe00008a8a8a0000fecefe0000aaaaaa0000fffeff000080aa800000ffeec00000aaaaa00000f9fef00000888aa80000fffedc0000aaaaaa0000ffffff00008000aa0000ff3fee0000aa0aaa0000fb0dfe00008a028a0000ff03fe0000aa00aa0000ff00ff,
  0x7ff7600000202aa020001fffdff0000aaaaaa00007f677f000022a2a280001fdfdfc0000aaaaaa000077777700002aaaaaa0003ffffff00015555550001dddddc00015555540001fdfdfc00011515140001fd9dfc00015555540001fffdff00010155010001ffdd8000015555400001f3fde000011115500001fffdb800015555540001ffffff00010001550001ffffdc00015555540001f73bfc00011515140001ff0ffc00015505540001ff03ff0001010101,
  0x40554040003fffbff00015555550000fecefe000045454500003fbfbf800015555540000eeeeeec00055555540007ffffff0002aaaaaa0003bbbbbb0002aaaaa80003fbfbf800022a2a280003fb3bf80002aaaaaa0003fffbff000202aa020003ffbb030002aaaa800003e7fbc00002222aa00003fffb700002aaaaaa0003ffffff00020002aa0003ffffbb0002aaaaa80003ee77f800022a2a280003fe1ff80002aa0aaa0003fe07ff00020202020003030303,
  0x7fff7ff0002aaaaaa0001fd9dfd00008a8a8a00007f7f7f00002aaaaaa8001ddddddc000aaaaaaa000fffffff0005555555000777777700055555550007f7f7f000045454500007f677f400055555540007fff7ff00040554050007ff760f00055555050007cff78000044455400007fff6ec00055555540007ffffff00040005550007ffff7700055555550007dceff000045454500007fc3ff400055415540007fc0fff000404040500070f0f0f0005050505,
  0x55555550003fb3bfb00011515150000fefefef00055555550003bbbbbb80015555554001fffffff000aaaaaaa000eeeeeee000aaaaaaa000fefefef0008a8a8a8000fecefec000aaaaaaa000fffefff00080aa80a000ffeec3e000aaaaa0a000f9fef0f000888aaa8000fffeddc000aaaaaaa000fffffff0008000aaa000ffffeee000aaaaaaa000fb9dfef0008a8a8a8000ff87fec000aa82aaa000ff81fff00080a280a000f3f3f3e000a0a0a0a000f0f0f0f,
  0x7f677f600022a2a2a2001fdfdfdf000aaaaaaa00077777770002aaaaaaa003fffffff0015555555001ddddddc0015555554001fdfdfdf0011515151001fd9dfd80015555554001fffdfff0010155015001ffdd8fc0015555454001f3fdedf0011115551001fffdbb80015555554001fffffff0010001555001ffffddc0015555554001f73bfdf0011515151001ff0ffd80015505554001ff4bfff0010145015001ffffffc0015555554001f3f3f3f0011111111,
  0x45454544003fbfbfbf0015555555000eeeeeeec0055555554007fffffff002aaaaaaa003bbbbbbb002aaaaaaa003fbfbfbf0022a2a2a2003fb3bfb3002aaaaaaa003fffbfff00202aa02a003ffbb3fb002aaaaaaa003e7fbdbf002222aaa2003fffb773002aaaaaaa003fffffff0020002aaa003ffffbbb002aaaaaaa003ee77fbf0022a2a2a2003fe1ffb3002aaaaaaa003fef7fff002028a02a003ffffffb002aaaaaaa003e7e7e7f00222222220033333333,
  0x7f7f7f7f002aaaaaaa801dddddddc00aaaaaaaa00ffffffff005555555500777777770055555555007f7f7f7f0045454545007f677f670055555555007fff7fff0040554055007ff767f70055555555007cff7b7f0044455545007fff6ee70055555555007fffffff0040005555007ffff7770055555555007dceff7f0045454545007fdbff670055555555007fdeffff0040514055007ffffff70055555555007cfcfcff0044444445007fffffff0055555555,
  0x55555555003bbbbbbb8015555555401ffffffff00aaaaaaaa00eeeeeeee00aaaaaaaa00fefefefe008a8a8a8a00fecefece00aaaaaaaa00fffefffe0080aa80aa00ffeecfee00aaaaaaaa00f9fef6fe00888aaa8a00fffeddce00aaaaaaaa00fffffffe008000aaaa00ffffeeee00aaaaaaaa00fb9dfefe008a8a8a8a00ffb7fece00aaaaaaaa00ffbdfffe0080a280aa00ffffffee00aaaaaaaa00f9f9f9fe008888888a00fffffffe00aaaaaaaa00ffffffff,
  0x77777777002aaaaaaaa03ffffffff015555555501dddddddc015555555401fdfdfdfc011515151401fd9dfd9c015555555401fffdfffc010155015401ffdd9fdc015555555401f3fdedfc011115551401fffdbb9c015555555401fffffffc010001555401ffffdddc015555555401f73bfdfc011515151401ff6ffd9c015555555401ff7bfffc010145015401ffffffdc015555555401f3f3f3fc011111111401fffffffc015555555401ffffffff0100000001,
  0x55555555407ffffffff02aaaaaaaa03bbbbbbbb02aaaaaaa803fbfbfbf8022a2a2a2803fb3bfb3802aaaaaaa803fffbfff80202aa02a803ffbb3fb802aaaaaaa803e7fbdbf802222aaa2803fffb773802aaaaaaa803fffffff8020002aaa803ffffbbb802aaaaaaa803ee77fbf8022a2a2a2803fedffb3802aaaaaaa803fef7fff802028a02a803ffffffb802aaaaaaa803e7e7e7f8022222222803fffffff802aaaaaaaa03ffffffff02000000020300000003,
  0xfffffffff05555555550777777777055555555507f7f7f7f0045454545007f677f670055555555007fff7fff0040554055007ff767f70055555555007cff7b7f0044455545007fff6ee70055555555007fffffff0040005555007ffff7770055555555007dceff7f0045454545007fdbff670055555555007fdeffff0040514055007ffffff70055555555007cfcfcff0044444445007fffffff4055555555407ffffffff0400000005070000000f0500000005,
  0xaaaaaaaaa0eeeeeeeee0aaaaaaaaa0fefefefef08a8a8a8a00fecefece00aaaaaaaa00fffefffe0080aa80aa00ffeecfee00aaaaaaaa00f9fef6fe00888aaa8a00fffeddce00aaaaaaaa00fffffffe008000aaaa00ffffeeee00aaaaaaaa00fb9dfefe008a8a8a8a00ffb7fece00aaaaaaaa00ffbdfffe0080a280aa00ffffffee00aaaaaaaa00f9f9f9fe008888888a80fffffffec0aaaaaaaaa0fffffffff080000000a0f0000003e0a0000000a0f0000000f
]

def freeTrace : List ℕ := [
  0x1ddddddddc15555555541fdfdfdfdf11515151511fd9dfd9c015555555401fffdfffc010155015401ffdd9fdc015555555401f3fdedfc011115551401fffdbb9c015555555401fffffffc010001555401ffffdddc015555555401f73bfdfc011515151401ff6ffd9c015555555401ff7bfffc010145015401ffffffdc015555555401f3f3f3fd011111111501fffffffd815555555541fffffffff10000000151f000000fc15000000541f0000003f1100000011,
  0xaaaaaaaaa1fbfbfbfbf02a2a2a2a21fb3bfb3b30aaaaaaa801fffbfff80002aa02a801ffbb3fb800aaaaaaa801e7fbdbf800222aaa2801fffb773800aaaaaaa801fffffff8000002aaa801ffffbbb800aaaaaaa801ee77fbf8002a2a2a2801fedffb3800aaaaaaa801fef7fff800028a02a801ffffffb800aaaaaaaa01e7e7e7fb002222222a01fffffffb00aaaaaaaaa1fffffffff000000002a1f000003fb0a000000aa1e0000007f02000000221300000033,
  0x1f7f7f7f7f05454545451f677f677f15555555551fff7fff0000554055001ff767f70015555555001cff7b7f0004455545001fff6ee70015555555001fffffff0000005555001ffff7770015555555001dceff7f0005454545001fdbff670015555555001fdeffff0000514055001ffffff74015555555401cfcfcff7004444445501fffffff6c15555555541fffffffff00000000551f00000ff715000005551c000000ff04000000451f000000ff1500000055,
  0xa8a8a8a8a1ecefecefe0aaaaaaaaa1ffefffeff00aa80aa001feecfee000aaaaaaa0019fef6fe00088aaa8a001ffeddce000aaaaaaa001ffffffe000000aaaa001fffeeee000aaaaaaa001b9dfefe000a8a8a8a001fb7fece000aaaaaaa001fbdfffe0000a280aa801fffffeec00aaaaaaaa019f9f9fef00888888aa81ffffffedc0aaaaaaaaa1fffffffff00000000aa1f00003fee0a00000aaa1b00000dfe0a0000028a1f000003fe0a000000aa1f000000ff,
  0x1d9dfd9dfc15555555541ffdfffdff01550155011fdd9fdc00155555540013fdedfc0011155514001ffdbb9c0015555554001ffffffc0000015554001fffdddc001555555400173bfdfc0015151514001f6ffd9c0015555554001f7bfffd0001450155001fffffdd80155555554013f3f3fde011111115501ffffffdb815555555541fffffffff00000001551f0000ffdc15000055541700003bfc15000015141f00000ffc15000005541f000003ff0100000101,
  0xaaaaaaaaa1ffbfffbff02aa02aa021fbb3fbb030aaaaaa80007fbdbf800022aaa28001ffb7738000aaaaaa8001ffffff8000002aaa8001fffbbb8000aaaaaa8000e77fbf8000a2a2a28001edffb38000aaaaaaa001ef7fffb00028a02aa001fffffbb000aaaaaaa8007e7e7fbc00222222aa01ffffffb700aaaaaaaaa1fffffffff00000002aa1f0003ffbb0a0000aaa80e000077f80a00002a281e00001ff80a00000aaa1e000007ff02000002020300000303,
  0x1ff7fff7ff05540554051f767f770f15555555050ff7b7f00004555450001ff6ee700015555550001ffffff00000055550001fff77700015555550001ceff7f00014545450001dbff6740015555554001deffff70005140555001fffff760015555555000fcfcff78004444455401ffffff6ec15555555541fffffffff00000005551f000fff7715000555551c0000eff014000054501c00003ff414000015541c00000fff04000004050f00000f0f0500000505,
  0xaa80aa80a1eecfeef3e0aaaaaaa0a1fef6fef0f08aaa8a0001feddce0000aaaaaa0001fffffe000000aaaa0001ffeeee0000aaaaaa00019dfefe00008a8a8a8001b7fecec000aaaaaaa001bdfffef000a280aaa001ffffeed000aaaaaaa001f9f9fef00088888aaa81fffffeddc0aaaaaaaaa1fffffffff0000000aaa1f003ffeee0a000aaaaa1b000ddfef080000a8a81800007fec0800002aaa1800001fff0a0000280a1f00003f3e0a00000a0a0f00000f0f,
  0x1dd9fddffc15555555541fdedfdf3f11555151111fdbb9c00015555540001fffffc00000155540001ffdddc000155555400013bfdfd000115151500016ffd9d800155555540017bfffdf0014501555001ffffddb0015555555001f3f3fdef011111155501fffffdbb815555555541fffffffff00000015551f00fffddc150055555417003bbfdf1500155151100000ffd81000005554140000bfff14000050151f0000fffc15000055541f00003f3f1100001111,
  0xaaaaaaaaa1fbdbfbe7f02aaa2a2221fb773b3330aaaaa80001fffff8000002aaa80001ffbbb80000aaaaaa000077fbfb00002a2a2a0000dffb3b0000aaaaaaa000f7fffbf0008a02aaa001ffffbb6000aaaaaaa201e7e7fbdf0022222aaa01fffffb7700aaaaaaaaa1fffffffff0000002aaa1f03fffbbb0a00aaaaaa0e00777fbf0a002aa2a20f003dffb3080002aaaa0c00037fff0a0002a02a1f0003fffb0a0000aaaa1e00007e7f02000022221300003333,
  0x1f7b7f7cff05554544451f6ee77fff15555555551fffff000000555500001ff777400015555540000eff7f700005454550001bff676c0015555554001effff7f0011405555001ffff76cc015555554401cfcff7bf004444555501fffff6eec15555555541fffffffff00000055551f0ffff77715055555551c00eeff7f14005545451f00fbff671100455555180006ffff14000540551f000ffff715000555551c0000fcff04000044451f0000ffff1500005555,
  0xaaa8a888a1eddcefffe0aaaaaaaaa1ffffeffff00aaaa80001feeeec0000aaaaaa0001dfefef0000a8a8aa80017fecedc000aaaaaaa001dfffeff000280aaaa801fffeed9c00aaaaaa8a019f9fef7f008888aaaa81ffffedddc0aaaaaaaaa1fffffffff000000aaaa1f3fffeeee0a0aaaaaaa1b0dddfefe0a02aa8a8a1f03f7fece02008aaaaa1300cdfffe0a002a80aa1f003fffee0a000aaaaa1b000df9fe0a0002888a1f0003fffe0a0000aaaa1f0000ffff,
  0x1dbb9dfffc15555555541ffffdffff01555500011fdddd800015555540001bfdfde00015151550000ffd9db80015555554001bfffdfe0005015555001fffddb380155555514013f3fdefe011111555501ffffdbbb815555555541fffffffff00000155551fffffdddc1555555554173bbbfdfc15155515141f0feffd9c050515555407039bfffc15015501541f00ffffdc150055555417003bf3fc15001511141f000ffffc15000555541f0003ffff0100010001,
  0xaaaaaaaaa1ffffbffff02aaaa00021fbbbb00030aaaaa800017fbfbc0000a2a2aa0001ffb3b70000aaaaaa80017fffbfc000a02aaaa001fffbb67000aaaaaa28007e7fbdfc002222aaaa01ffffb77700aaaaaaaaa1fffffffff000002aaaa1fffffbbbb0aaaaaaaa80e7777fbf80a2aaa2a281e1fdffb380a0a2aaaa80e0737fff80a02aa02a81e01ffffb80a00aaaaa80e0077e7f80a002a22281e001ffff80a000aaaaa1e0007ffff02000200020300030003,
  0x1ffff7ffff05555400051f7776000f15555500050ff7f7800014545540001ff676e00015555550000ffff7f80014055554001fff76ce0015555545000fcff7bf8004445555401ffff6eeec15555555541fffffffff00000555551fffff777715555555551ceeeff7f014555454501c3fbff67014145555501c0e6ffff014055405501c03ffff7014015555501c00efcff014005444501c003ffff414001555541c000fffff04000400050f000f000f0500050005,
  0xaaaa8000a1eeeec003e0aaaaa000a1fefef000f08a8aa80001fecedc0000aaaaaa0001fffeff000080aaaa8001ffeed9c000aaaaa8a001f9fef7f000888aaaaa81fffeddddc0aaaaaaaaa1fffffffff00000aaaaa1ffffeeeee0aaaaaaaaa19dddfefef08aaa8a8a0187f7fece00828aaaaa0181cdfffe0080aa80aa01807fffee00802aaaaa01801df9fe00800a888a818007fffec08002aaaaa18001fffff0a0028000a1f003f003e0a000a000a0f000f000f,
  0x1dddd800fc15555400541fdfde003f11515500111fd9db800015555540001fffdfe00010155550001ffddb380015555514001f3fdefef011115555501fffdbbbb815555555541fffffffff00001555551ffffddddc155555555413bbbfdfdf115551515110feffd9c010515555401039bfffc01015501540100ffffdc010055555401003bf3fd010015111501000ffffd810005555541400bfffff14005000151f00ff00fc15005500541f003f003f1100110011,
  0xaaaa800aa1fbfbc007f02a2aa00221fb3b700330aaaaa80001fffbfc000002aaaa0001ffbb670000aaaaa2a201e7fbdfdf00222aaaaa01fffb777700aaaaaaaaa1fffffffff00002aaaaa1ffffbbbbb0aaaaaaaaa07777fbfbf02aaa2a2a201fdffb3b300a2aaaa8000737fff80002aa02a80001ffffb80000aaaaaa000077e7fb00002a222a00001ffffb00802aaaaaa0c037fffff0a02a0002a1f03ff03fb0a00aa00aa1e007e007f02002200221300330033,
  0x1f7f7800ff05455400451f676e00ff15555500551fff7f800000555540001ff76cecc015555454401cff7bfbf004455555501fff6eeeec15555555541fffffffff00005555551ffff7777715555555550eeeff7f7f055545454503fbff677f014555555500e6ffff000055405500003ffff7400015555540000efcff700005444550100bffff6c10055555541806ffffff14054000551f0fff0ff715055505551c00fc00ff04004400451f00ff00ff1500550055,
  0xa8aa8028a1ecedc03fe0aaaaa00aa1ffeff00ff00aaaaaa801feed9dfc00aaaa8a8a019fef7f7f0088aaaaaa81ffedddddc0aaaaaaaaa1fffffffff0000aaaaaa1fffeeeeee0aaaaaaaaa1dddfefefe0aaa8a8a8a07f7fecefe028aaaaaaa01cdfffeff00aa80aa80007fffeec0002aaaaaa0001df9fef0002a888aa81037fffedc000aaaaaaa100dffffff0a2a8000aa1f3fff3fee0a0aaa0aaa1b0dfb0dfe0a028a028a1f03ff03fe0a00aa00aa1f00ff00ff,
  0x1d9db80ffc15555405541ffdfefdff01555555011fddb3bf80155551514013fdefefe011155555501ffdbbbbb815555555541fffffffff00015555551fffdddddc15555555541bbbfdfdfc15551515140feffd9dfc0515555554039bfffdff015501550100ffffdd80005555554000bbf3fde0005511155010effffdb810555555540cdbffffff14550001551fffffffdc1555555554173bf73bfc15151515141f0fff0ffc15055505541f03ff03ff0101010101,
  0xaaaaa0aaa1ffbfdfbff02aaaaaa021fbb677f030aaaa2a28007fbdfdfc0022aaaaaa01ffb7777700aaaaaaaaa1fffffffff0002aaaaaa1fffbbbbbb0aaaaaaaa81777fbfbf80aaa2a2a281fdffb3bf80a2aaaaaaa0737fffbff02aa02aa0201ffffbb0302aaaaaa800377e7fbc002aa222aa013dffffb700aaaaaaaaa1fb7ffffff08aa0002aa1fffffffbb0aaaaaaaa80e77ee77f80a2a2a2a281e1ffe1ff80a0aaa0aaa1e07fe07ff02020202020303030303,
  0x1ff7fbf7ff05555554051f76cefe0f15554545050ff7bfbf8004555555401ff6eeeeec15555555541fffffffff00055555551fff77777715555555550eeff7f7f015545454501fbff677f414555555540e6ffff7ff05540554050bffff760f055555550506efcff780055444554007bffff6ec15555555541f6fffffff11540005551fffffff7715555555551cefdceff014545454501c3ffc3ff414155415541c0ffc0fff04040404050f0f0f0f0f0505050505,
  0xaaaaaa80a1eed9dfc3e0aaa8a8a0a1fef7f7f0f08aaaaaaa81feddddddc0aaaaaaaaa1fffffffff000aaaaaaa1ffeeeeeee0aaaaaaaaa1ddfefefef0aa8a8a8a81f7fecefec08aaaaaaaa1cdfffefff0aa80aa80a17fffeec3e0aaaaaaa0a0ddf9fef0f0aa888aaa80f7fffeddc0aaaaaaaaa1edfffffff02a8000aaa1ffffffeee0aaaaaaaaa19dfb9dfef08a8a8a8a8187ff87fec082aa82aaa181ff81fff0a280a280a1f3f3f3f3e0a0a0a0a0a0f0f0f0f0f,
  0x1ddb3bf8fc15551514541fdefefedf11555555511fdbbbbbb815555555541fffffffff00155555551ffddddddc15555555541bbfdfdfdf15515151511effd9dfd8115555555419bfffdfff15501550150ffffdd8fc15555554541bbf3fdedf15511155511effffdbb815555555541dbfffffff05500015551ffffffddc155555555413bf73bfdf115151515110fff0ffd8105550555414bff4bfff14501450151ffffffffc15555555541f3f3f3f3f1111111111,
  0xaaa2a2aaa1fbdfdfdbf02aaaaaaa21fb77777730aaaaaaaaa1fffffffff002aaaaaaa1ffbbbbbbb0aaaaaaaaa177fbfbfbf0aa2a2a2a21dffb3bfb302aaaaaaaa137fffbfff0aa02aa02a1ffffbb3fb0aaaaaaaaa177e7fbdbf0aa222aaa21dffffb7730aaaaaaaaa1b7fffffff0aa0002aaa1ffffffbbb0aaaaaaaaa077ee77fbf02a2a2a2a201ffe1ffb30aaaaaaaaa0f7fef7fff08a028a02a1ffffffffb0aaaaaaaaa1e7e7e7e7f02222222221333333333,
  0x1f7bfbfb7f05555555451f6eeeeee715555555551fffffffff00555555551ff777777715555555550eff7f7f7f15454545451bff677f67055555555506ffff7fff15405540551ffff767f715555555550efcff7b7f15444555451bffff6ee7155555555516ffffffff15400055551ffffff77715555555550efdceff7f05454545451bffdbff6715555555551effdeffff11405140551ffffffff715555555551cfcfcfcff04444444451fffffffff1555555555,
  0xaaaaaaa8a1eddddddce0aaaaaaaaa1ffffffffe00aaaaaaaa1feeeeeeee0aaaaaaaaa1dfefefefe0a8a8a8a8a17fecefece0aaaaaaaaa0dfffefffe0a80aa80aa1fffeecfee0aaaaaaaaa1df9fef6fe0a888aaa8a17fffeddce0aaaaaaaaa0dfffffffe0a8000aaaa1fffffeeee0aaaaaaaaa1dfb9dfefe0a8a8a8a8a17ffb7fece0aaaaaaaaa1dffbdfffe0280a280aa1fffffffee0aaaaaaaaa19f9f9f9fe088888888a1ffffffffe0aaaaaaaaa1fffffffff,
  0x1dbbbbbb9c15555555541ffffffffc01555555541fdddddddc15555555541bfdfdfdfc15151515140ffd9dfd9c15555555541bfffdfffc15015501541fffdd9fdc15555555541bf3fdedfc15111555140ffffdbb9c15555555541bfffffffc15000155541fffffdddc15555555541bf73bfdfc15151515140fff6ffd9c15555555541bff7bfffc05014501541fffffffdc155555555413f3f3f3fc11111111141ffffffffc15555555541fffffffff0000000001,
  0xaaaaaaaa81ffffffff802aaaaaaa81fbbbbbbb80aaaaaaaa817fbfbfbf80a2a2a2a281ffb3bfb380aaaaaaaa817fffbfff80a02aa02a81fffbb3fb80aaaaaaaa817e7fbdbf80a222aaa281ffffb77380aaaaaaaa817fffffff80a0002aaa81fffffbbb80aaaaaaaa817ee77fbf80a2a2a2a281ffedffb380aaaaaaaa817fef7fff80a028a02a81fffffffb80aaaaaaaa807e7e7e7f802222222281ffffffff80aaaaaaaaa1fffffffff00000000020000000003,
  0x1ffffffff005555555501f7777777015555555500ff7f7f7f014545454501ff677f67015555555500ffff7fff014055405501fff767f7015555555500fcff7b7f014445554501ffff6ee7015555555500ffffffff014000555501fffff777015555555500fdceff7f014545454501ffdbff67015555555500ffdeffff014051405501fffffff7015555555500fcfcfcff004444444501ffffffff415555555541fffffffff0000000005000000000f0000000005,
  0xaaaaaaaa01eeeeeeee00aaaaaaaa01fefefefe008a8a8a8a01fecefece00aaaaaaaa01fffefffe0080aa80aa01ffeecfee00aaaaaaaa01f9fef6fe00888aaa8a01fffeddce00aaaaaaaa01fffffffe008000aaaa01ffffeeee00aaaaaaaa01fb9dfefe008a8a8a8a01ffb7fece00aaaaaaaa01ffbdfffe0080a280aa01ffffffee00aaaaaaaa01f9f9f9fe008888888a81fffffffec0aaaaaaaaa1fffffffff000000000a000000003e000000000a000000000f,
  0x1dddddddc015555555401fdfdfdfc011515151401fd9dfd9c015555555401fffdfffc010155015401ffdd9fdc015555555401f3fdedfc011115551401fffdbb9c015555555401fffffffc010001555401ffffdddc015555555401f73bfdfc011515151401ff6ffd9c015555555401ff7bfffc010145015401ffffffdc015555555401f3f3f3fd011111111501fffffffd815555555541fffffffff000000001500000000fc0000000054000000003f0000000011,
  0xaaaaaaa801fbfbfbf8002a2a2a2801fb3bfb3800aaaaaaa801fffbfff80002aa02a801ffbb3fb800aaaaaaa801e7fbdbf800222aaa2801fffb773800aaaaaaa801fffffff8000002aaa801ffffbbb800aaaaaaa801ee77fbf8002a2a2a2801fedffb3800aaaaaaa801fef7fff800028a02a801ffffffb800aaaaaaaa01e7e7e7fb002222222a01fffffffb00aaaaaaaaa1fffffffff000000002a00000003fb00000000aa000000007f00000000220000000033,
  0x1f7f7f7f0005454545001f677f670015555555001fff7fff0000554055001ff767f70015555555001cff7b7f0004455545001fff6ee70015555555001fffffff0000005555001ffff7770015555555001dceff7f0005454545001fdbff670015555555001fdeffff0000514055001ffffff74015555555401cfcfcff7004444445501fffffff6c15555555541fffffffff00000000550000000ff7000000055500000000ff000000004500000000ff0000000055,
  0xa8a8a8a001ecefece000aaaaaaa001ffefffe0000aa80aa001feecfee000aaaaaaa0019fef6fe00088aaa8a001ffeddce000aaaaaaa001ffffffe000000aaaa001fffeeee000aaaaaaa001b9dfefe000a8a8a8a001fb7fece000aaaaaaa001fbdfffe0000a280aa801fffffeec00aaaaaaaa019f9f9fef00888888aa81ffffffedc0aaaaaaaaa1fffffffff00000000aa0000003fee0000000aaa0000000dfe000000028a00000003fe00000000aa00000000ff,
  0x1d9dfd9c0015555554001ffdfffc0001550154001fdd9fdc00155555540013fdedfc0011155514001ffdbb9c0015555554001ffffffc0000015554001fffdddc001555555400173bfdfc0015151514001f6ffd9c0015555554001f7bfffd0001450155001fffffdd80155555554013f3f3fde011111115501ffffffdb815555555541fffffffff0000000155000000ffdc00000055540000003bfc00000015140000000ffc000000055400000003ff0000000101,
  0xaaaaaa8001ffbfff80002aa02a8001fbb3fb8000aaaaaa80007fbdbf800022aaa28001ffb7738000aaaaaa8001ffffff8000002aaa8001fffbbb8000aaaaaa8000e77fbf8000a2a2a28001edffb38000aaaaaaa001ef7fffb00028a02aa001fffffbb000aaaaaaa8007e7e7fbc00222222aa01ffffffb700aaaaaaaaa1fffffffff00000002aa000003ffbb000000aaa800000077f80000002a280000001ff80000000aaa00000007ff00000002020000000303,
  0x1ff7fff00005540550001f767f700015555550000ff7b7f00004555450001ff6ee700015555550001ffffff00000055550001fff77700015555550001ceff7f00014545450001dbff6740015555554001deffff70005140555001fffff760015555555000fcfcff78004444455401ffffff6ec15555555541fffffffff000000055500000fff770000055555000000eff000000054500000003ff400000015540000000fff00000004050000000f0f0000000505,
  0xaa80aa0001eecfee0000aaaaaa0001fef6fe00008aaa8a0001feddce0000aaaaaa0001fffffe000000aaaa0001ffeeee0000aaaaaa00019dfefe00008a8a8a8001b7fecec000aaaaaaa001bdfffef000a280aaa001ffffeed000aaaaaaa001f9f9fef00088888aaa81fffffeddc0aaaaaaaaa1fffffffff0000000aaa00003ffeee00000aaaaa00000ddfef000000a8a80000007fec0000002aaa0000001fff000000280a0000003f3e0000000a0a0000000f0f,
  0x1dd9fdc00015555540001fdedfc00011555140001fdbb9c00015555540001fffffc00000155540001ffdddc000155555400013bfdfd000115151500016ffd9d800155555540017bfffdf0014501555001ffffddb0015555555001f3f3fdef011111155501fffffdbb815555555541fffffffff00000015550000fffddc000055555400003bbfdf0000155151000000ffd80000005554000000bfff0000005015000000fffc00000055540000003f3f0000001111,
  0xaaaaa80001fbdbf800002aaa280001fb77380000aaaaa80001fffff8000002aaa80001ffbbb80000aaaaaa000077fbfb00002a2a2a0000dffb3b0000aaaaaaa000f7fffbf0008a02aaa001ffffbb6000aaaaaaa201e7e7fbdf0022222aaa01fffffb7700aaaaaaaaa1fffffffff0000002aaa0003fffbbb0000aaaaaa0000777fbf00002aa2a200003dffb3000002aaaa0000037fff000002a02a000003fffb000000aaaa0000007e7f00000022220000003333,
  0x1f7b7f000005554500001f6ee7000015555500001fffff000000555500001ff777400015555540000eff7f700005454550001bff676c0015555554001effff7f0011405555001ffff76cc015555554401cfcff7bf004444555501fffff6eec15555555541fffffffff0000005555000ffff77700055555550000eeff7f00005545450000fbff670000455555000006ffff000005405500000ffff70000055555000000fcff0000004445000000ffff0000005555,
  0xaaa8a00001eddce00000aaaaa00001ffffe000000aaaa80001feeeec0000aaaaaa0001dfefef0000a8a8aa80017fecedc000aaaaaaa001dfffeff000280aaaa801fffeed9c00aaaaaa8a019f9fef7f008888aaaa81ffffedddc0aaaaaaaaa1fffffffff000000aaaa003fffeeee000aaaaaaa000dddfefe0002aa8a8a0003f7fece00008aaaaa0000cdfffe00002a80aa00003fffee00000aaaaa00000df9fe000002888a000003fffe000000aaaa000000ffff,
  0x1dbb9c000015555400001ffffd000001555500001fdddd800015555540001bfdfde00015151550000ffd9db80015555554001bfffdfe0005015555001fffddb380155555514013f3fdefe011111555501ffffdbbb815555555541fffffffff000001555500ffffdddc0055555554003bbbfdfc0015551514000feffd9c000515555400039bfffc00015501540000ffffdc000055555400003bf3fc000015111400000ffffc0000055554000003ffff0000010001,
  0xaaaaa00001ffffb000002aaaa00001fbbbb00000aaaaa800017fbfbc0000a2a2aa0001ffb3b70000aaaaaa80017fffbfc000a02aaaa001fffbb67000aaaaaa28007e7fbdfc002222aaaa01ffffb77700aaaaaaaaa1fffffffff000002aaaa03ffffbbbb00aaaaaaa8007777fbf8002aaa2a28001fdffb38000a2aaaa8000737fff80002aa02a80001ffffb80000aaaaa8000077e7f800002a222800001ffff800000aaaaa000007ffff00000200020000030003,
  0x1ffff7000005555500001f7776000015555500000ff7f7800014545540001ff676e00015555550000ffff7f80014055554001fff76ce0015555545000fcff7bf8004445555401ffff6eeec15555555541fffffffff00000555550fffff7777055555555500eeeff7f00055545450003fbff6700014555550000e6ffff000055405500003ffff7000015555500000efcff0000054445000003ffff4000015555400000fffff000004000500000f000f0000050005,
  0xaaaaa00001eeeed00000aaaaa00001fefef000008a8aa80001fecedc0000aaaaaa0001fffeff000080aaaa8001ffeed9c000aaaaa8a001f9fef7f000888aaaaa81fffeddddc0aaaaaaaaa1fffffffff00000aaaaa1ffffeeeee0aaaaaaaaa0ddddfefef00aaa8a8a0007f7fece00028aaaaa0001cdfffe0000aa80aa00007fffee00002aaaaa00001df9fe00000a888a800007fffec00002aaaaa00001fffff000028000a00003f003e00000a000a00000f000f,
  0x1ddddb000015555500001fdfde000011515500001fd9db800015555540001fffdfe00010155550001ffddb380015555514001f3fdefef011115555501fffdbbbb815555555541fffffffff00001555551ffffddddc15555555541bbbbfdfdf155551515100feffd9c000515555400039bfffc00015501540000ffffdc000055555400003bf3fd000015111500000ffffd800005555540000bfffff00005000150000ff00fc000055005400003f003f0000110011,
  0xaaaaa00001fbfbd000002a2aa00001fb3b700000aaaaa80001fffbfc000002aaaa0001ffbb670000aaaaa2a201e7fbdfdf00222aaaaa01fffb777700aaaaaaaaa1fffffffff00002aaaaa1ffffbbbbb0aaaaaaaaa17777fbfbf0aaaa2a2a21dfdffb3b300a2aaaa8000737fff80002aa02a80001ffffb80000aaaaaa000077e7fb00002a222a00001ffffb00002aaaaaa00037fffff0002a0002a0003ff03fb0000aa00aa00007e007f00002200220000330033,
  0x1f7f7b000005455500001f676e000015555500001fff7f800000555540001ff76cecc015555454401cff7bfbf004455555501fff6eeeec15555555541fffffffff00005555551ffff7777715555555550eeeff7f7f15554545451bfbff677f054555555500e6ffff000055405500003ffff7400015555540000efcff700005444550000bffff6c00055555540006ffffff0005400055000fff0ff700055505550000fc00ff00004400450000ff00ff0000550055,
  0xa8aaa00001ecedd00000aaaaa00001ffeff000000aaaaaa801feed9dfc00aaaa8a8a019fef7f7f0088aaaaaa81ffedddddc0aaaaaaaaa1fffffffff0000aaaaaa1fffeeeeee0aaaaaaaaa1dddfefefe0aaa8a8a8a17f7fecefe0a8aaaaaaa0dcdfffeff00aa80aa80007fffeec0002aaaaaa0001df9fef0002a888aa80037fffedc000aaaaaaa000dffffff002a8000aa003fff3fee000aaa0aaa000dfb0dfe00028a028a0003ff03fe0000aa00aa0000ff00ff,
  0x1d9dbb000015555500001ffdfeff0001555555001fddb3bf80155551514013fdefefe011155555501ffdbbbbb815555555541fffffffff00015555551fffdddddc15555555541bbbfdfdfc15551515140feffd9dfc15155555541b9bfffdff155501550100ffffdd80005555554000bbf3fde0005511155000effffdb8005555555400dbffffff005500015500ffffffdc0055555554003bf73bfc0015151514000fff0ffc00055505540003ff03ff0001010101,
  0xaaaaa02001ffbfdff0002aaaaaa001fbb677f000aaaa2a28007fbdfdfc0022aaaaaa01ffb7777700aaaaaaaaa1fffffffff0002aaaaaa1fffbbbbbb0aaaaaaaa81777fbfbf80aaa2a2a281fdffb3bf80a2aaaaaaa1737fffbff0aaa02aa021dffffbb0302aaaaaa800377e7fbc002aa222aa003dffffb7002aaaaaaaa03b7ffffff02aa0002aa03ffffffbb00aaaaaaa80077ee77f8002a2a2a28001ffe1ff8000aaa0aaa0007fe07ff00020202020003030303,
  0x1ff7fbff0005555555001f76cefe0015554545000ff7bfbf8004555555401ff6eeeeec15555555541fffffffff00055555551fff77777715555555550eeff7f7f015545454501fbff677f414555555540e6ffff7ff15540554051bffff760f055555550506efcff780055444554007bffff6ec0555555554076fffffff05540005550fffffff77055555555500efdceff00054545450003ffc3ff40015541554000ffc0fff0004040405000f0f0f0f0005050505,
  0xaaaaaaa001eed9dfd000aaa8a8a001fef7f7f0008aaaaaaa81feddddddc0aaaaaaaaa1fffffffff000aaaaaaa1ffeeeeeee0aaaaaaaaa1ddfefefef0aa8a8a8a81f7fecefec08aaaaaaaa1cdfffefff0aa80aa80a17fffeec3e0aaaaaaa0a0ddf9fef0f0aa888aaa80f7fffeddc0aaaaaaaaa0edfffffff0aa8000aaa1ffffffeee0aaaaaaaaa0ddfb9dfef00a8a8a8a8007ff87fec002aa82aaa001ff81fff00280a280a003f3f3f3e000a0a0a0a000f0f0f0f,
  0x1ddb3bfb0015551515001fdefefef011555555501fdbbbbbb815555555541fffffffff00155555551ffddddddc15555555541bbfdfdfdf15515151511effd9dfd8115555555419bfffdfff15501550150ffffdd8fc15555554541bbf3fdedf15511155511effffdbb815555555541dbfffffff15500015551ffffffddc15555555541bbf73bfdf155151515100fff0ffd8005550555400bff4bfff005014501500fffffffc0055555554003f3f3f3f0011111111,
  0xaaa2a2a201fbdfdfdf002aaaaaaa01fb77777700aaaaaaaaa1fffffffff002aaaaaaa1ffbbbbbbb0aaaaaaaaa177fbfbfbf0aa2a2a2a21dffb3bfb302aaaaaaaa137fffbfff0aa02aa02a1ffffbb3fb0aaaaaaaaa177e7fbdbf0aa222aaa21dffffb7730aaaaaaaaa1b7fffffff0aa0002aaa1ffffffbbb0aaaaaaaaa177ee77fbf0aa2a2a2a21dffe1ffb302aaaaaaaa037fef7fff02a028a02a03fffffffb00aaaaaaaa007e7e7e7f00222222220033333333,
  0x1f7bfbfbf005555555501f6eeeeeec15555555541fffffffff00555555551ff777777715555555550eff7f7f7f15454545451bff677f67055555555506ffff7fff15405540551ffff767f715555555550efcff7b7f15444555451bffff6ee7155555555516ffffffff15400055551ffffff77715555555550efdceff7f15454545451bffdbff67055555555506ffdeffff05405140550ffffffff7055555555500fcfcfcff004444444500ffffffff0055555555,
  0xaaaaaaaa81edddddddc0aaaaaaaaa1fffffffff00aaaaaaaa1feeeeeeee0aaaaaaaaa1dfefefefe0a8a8a8a8a17fecefece0aaaaaaaaa0dfffefffe0a80aa80aa1fffeecfee0aaaaaaaaa1df9fef6fe0a888aaa8a17fffeddce0aaaaaaaaa0dfffffffe0a8000aaaa1fffffeeee0aaaaaaaaa1dfb9dfefe0a8a8a8a8a17ffb7fece0aaaaaaaaa0dffbdfffe0a80a280aa1fffffffee0aaaaaaaaa0df9f9f9fe028888888a03fffffffe00aaaaaaaa00ffffffff,
  0x1dbbbbbbb815555555541fffffffff01555555551fdddddddc15555555541bfdfdfdfc15151515140ffd9dfd9c15555555541bfffdfffc15015501541fffdd9fdc15555555541bf3fdedfc15111555140ffffdbb9c15555555541bfffffffc15000155541fffffdddc15555555541bf73bfdfc15151515140fff6ffd9c15555555541bff7bfffc15014501541fffffffdc15555555541bf3f3f3fc15111111140ffffffffc055555555403ffffffff0100000001,
  0xaaaaaaaaa1fffffffff02aaaaaaaa1fbbbbbbbb0aaaaaaaa817fbfbfbf80a2a2a2a281ffb3bfb380aaaaaaaa817fffbfff80a02aa02a81fffbb3fb80aaaaaaaa817e7fbdbf80a222aaa281ffffb77380aaaaaaaa817fffffff80a0002aaa81fffffbbb80aaaaaaaa817ee77fbf80a2a2a2a281ffedffb380aaaaaaaa817fef7fff80a028a02a81fffffffb80aaaaaaaa817e7e7e7f80a222222281ffffffff80aaaaaaaaa07ffffffff02000000020300000003,
  0x1fffffffff05555555551f7777777715555555550ff7f7f7f014545454501ff677f67015555555500ffff7fff014055405501fff767f7015555555500fcff7b7f014445554501ffff6ee7015555555500ffffffff014000555501fffff777015555555500fdceff7f014545454501ffdbff67015555555500ffdeffff014051405501fffffff7015555555500fcfcfcff014444444501ffffffff415555555540fffffffff04000000050f0000000f0500000005,
  0xaaaaaaaaa1eeeeeeeee0aaaaaaaaa1fefefefef08a8a8a8a01fecefece00aaaaaaaa01fffefffe0080aa80aa01ffeecfee00aaaaaaaa01f9fef6fe00888aaa8a01fffeddce00aaaaaaaa01fffffffe008000aaaa01ffffeeee00aaaaaaaa01fb9dfefe008a8a8a8a01ffb7fece00aaaaaaaa01ffbdfffe0080a280aa01ffffffee00aaaaaaaa01f9f9f9fe008888888a81fffffffec0aaaaaaaaa1fffffffff080000000a1f0000003e0a0000000a0f0000000f,
  0x1ddddddddc15555555541fdfdfdfdf11515151511fd9dfd9c015555555401fffdfffc010155015401ffdd9fdc015555555401f3fdedfc011115551401fffdbb9c015555555401fffffffc010001555401ffffdddc015555555401f73bfdfc011515151401ff6ffd9c015555555401ff7bfffc010145015401ffffffdc015555555401f3f3f3fd011111111501fffffffd815555555541fffffffff10000000151f000000fc15000000541f0000003f1100000011
]

def lateTrace : List ℕ := [
  0xaaaaa02001ffbfdff0002aaaaaa001fbb677f000aaaa2a28007fbdfdfc0022aaaaaa01ffb7777700aaaaaaaaa1fffffffff0002aaaaaa1fffbbbbbb0aaaaaaaa81777fbfbf80aaa2a2a281fdffb3bf80a2aaaaaaa1737fffbff0aaa02aa021dffffbb0302aaaaaa800377e7fbc002aa222aa003dffffb7002aaaaaaaa03b7ffffff02aa0002aa03ffffffbb00aaaaaaa80077ee77f8002a2a2a28001ffe1ff8000aaa0aaa0007fe07ff00020202020003030303,
  0x1ff7fbff0005555555001f76cefe0015554545000ff7bfbf8004555555401ff6eeeeec15555555541fffffffff00055555551fff77777715555555550eeff7f7f015545454501fbff677f414555555540e6ffff7ff15540554051bffff760f055555550506efcff780055444554007bffff6ec0555555554076fffffff05540005550fffffff77055555555500efdceff00054545450003ffc3ff40015541554000ffc0fff0004040405000f0f0f0f0005050505,
  0xaaaaaaa001eed9dfd000aaa8a8a001fef7f7f0008aaaaaaa81feddddddc0aaaaaaaaa1fffffffff000aaaaaaa1ffeeeeeee0aaaaaaaaa1ddfefefef0aa8a8a8a81f7fecefec08aaaaaaaa1cdfffefff0aa80aa80a17fffeec3e0aaaaaaa0a0ddf9fef0f0aa888aaa80f7fffeddc0aaaaaaaaa0edfffffff0aa8000aaa1ffffffeee0aaaaaaaaa0ddfb9dfef00a8a8a8a8007ff87fec002aa82aaa001ff81fff00280a280a003f3f3f3e000a0a0a0a000f0f0f0f,
  0x1ddb3bfb0015551515001fdefefef011555555501fdbbbbbb815555555541fffffffff00155555551ffddddddc15555555541bbfdfdfdf15515151511effd9dfd8115555555419bfffdfff15501550150ffffdd8fc15555554541bbf3fdedf15511155511effffdbb815555555541dbfffffff15500015551ffffffddc15555555541bbf73bfdf155151515100fff0ffd8005550555400bff4bfff005014501500fffffffc0055555554003f3f3f3f0011111111,
  0xaaa2a2a201fbdfdfdf002aaaaaaa01fb77777700aaaaaaaaa1fffffffff002aaaaaaa1ffbbbbbbb0aaaaaaaaa177fbfbfbf0aa2a2a2a21dffb3bfb302aaaaaaaa137fffbfff0aa02aa02a1ffffbb3fb0aaaaaaaaa177e7fbdbf0aa222aaa21dffffb7730aaaaaaaaa1b7fffffff0aa0002aaa1ffffffbbb0aaaaaaaaa177ee77fbf0aa2a2a2a21dffe1ffb302aaaaaaaa037fef7fff02a028a02a03fffffffb00aaaaaaaa007e7e7e7f00222222220033333333,
  0x1f7bfbfbf005555555501f6eeeeeec15555555541fffffffff00555555551ff777777715555555550eff7f7f7f15454545451bff677f67055555555506ffff7fff15405540551ffff767f715555555550efcff7b7f15444555451bffff6ee7155555555516ffffffff15400055551ffffff77715555555550efdceff7f15454545451bffdbff67055555555506ffdeffff05405140550ffffffff7055555555500fcfcfcff004444444500ffffffff0055555555,
  0xaaaaaaaa81edddddddc0aaaaaaaaa1fffffffff00aaaaaaaa1feeeeeeee0aaaaaaaaa1dfefefefe0a8a8a8a8a17fecefece0aaaaaaaaa0dfffefffe0a80aa80aa1fffeecfee0aaaaaaaaa1df9fef6fe0a888aaa8a17fffeddce0aaaaaaaaa0dfffffffe0a8000aaaa1fffffeeee0aaaaaaaaa1dfb9dfefe0a8a8a8a8a17ffb7fece0aaaaaaaaa0dffbdfffe0a80a280aa1fffffffee0aaaaaaaaa0df9f9f9fe028888888a03fffffffe00aaaaaaaa00ffffffff,
  0x1dbbbbbbb815555555541fffffffff01555555551fdddddddc15555555541bfdfdfdfc15151515140ffd9dfd9c15555555541bfffdfffc15015501541fffdd9fdc15555555541bf3fdedfc15111555140ffffdbb9c15555555541bfffffffc15000155541fffffdddc15555555541bf73bfdfc15151515140fff6ffd9c15555555541bff7bfffc15014501541fffffffdc15555555541bf3f3f3fc15111111140ffffffffc055555555401ffffffff0000000001,
  0xaaaaaaaaa1fffffffff02aaaaaaaa1fbbbbbbbb0aaaaaaaa817fbfbfbf80a2a2a2a281ffb3bfb380aaaaaaaa817fffbfff80a02aa02a81fffbb3fb80aaaaaaaa817e7fbdbf80a222aaa281ffffb77380aaaaaaaa817fffffff80a0002aaa81fffffbbb80aaaaaaaa817ee77fbf80a2a2a2a281ffedffb380aaaaaaaa817fef7fff80a028a02a81fffffffb80aaaaaaaa817e7e7e7f80a222222281ffffffff80aaaaaaaaa03ffffffff00000000020000000003,
  0x1fffffffff05555555551f7777777715555555550ff7f7f7f014545454501ff677f67015555555500ffff7fff014055405501fff767f7015555555500fcff7b7f014445554501ffff6ee7015555555500ffffffff014000555501fffff777015555555500fdceff7f014545454501ffdbff67015555555500ffdeffff014051405501fffffff7015555555500fcfcfcff014444444501ffffffff4155555555407ffffffff0000000005000000000f0000000005,
  0xaaaaaaaaa1eeeeeeeee0aaaaaaaaa1fefefefef08a8a8a8a01fecefece00aaaaaaaa01fffefffe0080aa80aa01ffeecfee00aaaaaaaa01f9fef6fe00888aaa8a01fffeddce00aaaaaaaa01fffffffe008000aaaa01ffffeeee00aaaaaaaa01fb9dfefe008a8a8a8a01ffb7fece00aaaaaaaa01ffbdfffe0080a280aa01ffffffee00aaaaaaaa01f9f9f9fe008888888a81fffffffec0aaaaaaaaa0fffffffff000000000a000000003e000000000a000000000f,
  0x1ddddddddc15555555541fdfdfdfdf11515151511fd9dfd9c015555555401fffdfffc010155015401ffdd9fdc015555555401f3fdedfc011115551401fffdbb9c015555555401fffffffc010001555401ffffdddc015555555401f73bfdfc011515151401ff6ffd9c015555555401ff7bfffc010145015401ffffffdc015555555401f3f3f3fd011111111501fffffffd815555555541fffffffff000000001500000000fc0000000054000000003f0000000011,
  0xaaaaaaaaa1fbfbfbfbf02a2a2a2a21fb3bfb3b30aaaaaaa801fffbfff80002aa02a801ffbb3fb800aaaaaaa801e7fbdbf800222aaa2801fffb773800aaaaaaa801fffffff8000002aaa801ffffbbb800aaaaaaa801ee77fbf8002a2a2a2801fedffb3800aaaaaaa801fef7fff800028a02a801ffffffb800aaaaaaaa01e7e7e7fb002222222a01fffffffb00aaaaaaaaa1fffffffff000000002a00000003fb00000000aa000000007f00000000220000000033,
  0x1f7f7f7f7f05454545451f677f677f15555555551fff7fff0000554055001ff767f70015555555001cff7b7f0004455545001fff6ee70015555555001fffffff0000005555001ffff7770015555555001dceff7f0005454545001fdbff670015555555001fdeffff0000514055001ffffff74015555555401cfcfcff7004444445501fffffff6c15555555541fffffffff00000000550000000ff7000000055500000000ff000000004500000000ff0000000055,
  0xa8a8a8a8a1ecefecefe0aaaaaaaaa1ffefffeff00aa80aa001feecfee000aaaaaaa0019fef6fe00088aaa8a001ffeddce000aaaaaaa001ffffffe000000aaaa001fffeeee000aaaaaaa001b9dfefe000a8a8a8a001fb7fece000aaaaaaa001fbdfffe0000a280aa801fffffeec00aaaaaaaa019f9f9fef00888888aa81ffffffedc0aaaaaaaaa1fffffffff00000000aa0000003fee0000000aaa0000000dfe000000028a00000003fe00000000aa00000000ff,
  0x1d9dfd9dfc15555555541ffdfffdff01550155011fdd9fdc00155555540013fdedfc0011155514001ffdbb9c0015555554001ffffffc0000015554001fffdddc001555555400173bfdfc0015151514001f6ffd9c0015555554001f7bfffd0001450155001fffffdd80155555554013f3f3fde011111115501ffffffdb815555555541fffffffff0000000155000000ffdc00000055540000003bfc00000015140000000ffc000000055400000003ff0000000101,
  0xaaaaaaaaa1ffbfffbff02aa02aa021fbb3fbb030aaaaaa80007fbdbf800022aaa28001ffb7738000aaaaaa8001ffffff8000002aaa8001fffbbb8000aaaaaa8000e77fbf8000a2a2a28001edffb38000aaaaaaa001ef7fffb00028a02aa001fffffbb000aaaaaaa8007e7e7fbc00222222aa01ffffffb700aaaaaaaaa1fffffffff00000002aa000003ffbb000000aaa800000077f80000002a280000001ff80000000aaa00000007ff00000002020000000303,
  0x1ff7fff7ff05540554051f767f770f15555555050ff7b7f00004555450001ff6ee700015555550001ffffff00000055550001fff77700015555550001ceff7f00014545450001dbff6740015555554001deffff70005140555001fffff760015555555000fcfcff78004444455401ffffff6ec15555555541fffffffff000000055500000fff770000055555000000eff000000054500000003ff400000015540000000fff00000004050000000f0f0000000505,
  0xaa80aa80a1eecfeef3e0aaaaaaa0a1fef6fef0f08aaa8a0001feddce0000aaaaaa0001fffffe000000aaaa0001ffeeee0000aaaaaa00019dfefe00008a8a8a8001b7fecec000aaaaaaa001bdfffef000a280aaa001ffffeed000aaaaaaa001f9f9fef00088888aaa81fffffeddc0aaaaaaaaa1fffffffff0000000aaa00003ffeee00000aaaaa00000ddfef000000a8a80000007fec0000002aaa0000001fff000000280a0000003f3e0000000a0a0000000f0f,
  0x1dd9fddffc15555555541fdedfdf3f11555151111fdbb9c00015555540001fffffc00000155540001ffdddc000155555400013bfdfd000115151500016ffd9d800155555540017bfffdf0014501555001ffffddb0015555555001f3f3fdef011111155501fffffdbb815555555541fffffffff00000015550000fffddc000055555400003bbfdf0000155151000000ffd80000005554000000bfff0000005015000000fffc00000055540000003f3f0000001111,
  0xaaaaaaaaa1fbdbfbe7f02aaa2a2221fb773b3330aaaaa80001fffff8000002aaa80001ffbbb80000aaaaaa000077fbfb00002a2a2a0000dffb3b0000aaaaaaa000f7fffbf0008a02aaa001ffffbb6000aaaaaaa201e7e7fbdf0022222aaa01fffffb7700aaaaaaaaa1fffffffff0000002aaa0003fffbbb0000aaaaaa0000777fbf00002aa2a200003dffb3000002aaaa0000037fff000002a02a000003fffb000000aaaa0000007e7f00000022220000003333,
  0x1f7b7f7cff05554544451f6ee77fff15555555551fffff000000555500001ff777400015555540000eff7f700005454550001bff676c0015555554001effff7f0011405555001ffff76cc015555554401cfcff7bf004444555501fffff6eec15555555541fffffffff0000005555000ffff77700055555550000eeff7f00005545450000fbff670000455555000006ffff000005405500000ffff70000055555000000fcff0000004445000000ffff0000005555,
  0xaaa8a888a1eddcefffe0aaaaaaaaa1ffffeffff00aaaa80001feeeec0000aaaaaa0001dfefef0000a8a8aa80017fecedc000aaaaaaa001dfffeff000280aaaa801fffeed9c00aaaaaa8a019f9fef7f008888aaaa81ffffedddc0aaaaaaaaa1fffffffff000000aaaa003fffeeee000aaaaaaa000dddfefe0002aa8a8a0003f7fece00008aaaaa0000cdfffe00002a80aa00003fffee00000aaaaa00000df9fe000002888a000003fffe000000aaaa000000ffff,
  0x1dbb9dfffc15555555541ffffdffff01555500011fdddd800015555540001bfdfde00015151550000ffd9db80015555554001bfffdfe0005015555001fffddb380155555514013f3fdefe011111555501ffffdbbb815555555541fffffffff000001555500ffffdddc0055555554003bbbfdfc0015551514000feffd9c000515555400039bfffc00015501540000ffffdc000055555400003bf3fc000015111400000ffffc0000055554000001ffff0000000001,
  0xaaaaaaaaa1ffffbffff02aaaa00021fbbbb00030aaaaa800017fbfbc0000a2a2aa0001ffb3b70000aaaaaa80017fffbfc000a02aaaa001fffbb67000aaaaaa28007e7fbdfc002222aaaa01ffffb77700aaaaaaaaa1fffffffff000002aaaa03ffffbbbb00aaaaaaa8007777fbf8002aaa2a28001fdffb38000a2aaaa8000737fff80002aa02a80001ffffb80000aaaaa8000077e7f800002a222800001ffff800000aaaaa000003ffff00000000020000000003,
  0x1ffff7ffff05555400051f7776000f15555500050ff7f7800014545540001ff676e00015555550000ffff7f80014055554001fff76ce0015555545000fcff7bf8004445555401ffff6eeec15555555541fffffffff00000555550fffff7777055555555500eeeff7f00055545450003fbff6700014555550000e6ffff000055405500003ffff7000015555500000efcff0000054445000003ffff40000155554000007ffff0000000005000000000f0000000005,
  0xaaaa8000a1eeeec003e0aaaaa000a1fefef000f08a8aa80001fecedc0000aaaaaa0001fffeff000080aaaa8001ffeed9c000aaaaa8a001f9fef7f000888aaaaa81fffeddddc0aaaaaaaaa1fffffffff00000aaaaa1ffffeeeee0aaaaaaaaa0ddddfefef00aaa8a8a0007f7fece00028aaaaa0001cdfffe0000aa80aa00007fffee00002aaaaa00001df9fe00000a888a800007fffec00002aaaaa00000fffff000000000a000000003e000000000a000000000f,
  0x1dddd800fc15555400541fdfde003f11515500111fd9db800015555540001fffdfe00010155550001ffddb380015555514001f3fdefef011115555501fffdbbbb815555555541fffffffff00001555551ffffddddc15555555541bbbbfdfdf155551515100feffd9c000515555400039bfffc00015501540000ffffdc000055555400003bf3fd000015111500000ffffd8000055555400001fffff000000001500000000fc0000000054000000003f0000000011,
  0xaaaa800aa1fbfbc007f02a2aa00221fb3b700330aaaaa80001fffbfc000002aaaa0001ffbb670000aaaaa2a201e7fbdfdf00222aaaaa01fffb777700aaaaaaaaa1fffffffff00002aaaaa1ffffbbbbb0aaaaaaaaa17777fbfbf0aaaa2a2a21dfdffb3b300a2aaaa8000737fff80002aa02a80001ffffb80000aaaaaa000077e7fb00002a222a00001ffffb00000aaaaaa00003fffff000000002a00000003fb00000000aa000000007f00000000220000000033,
  0x1f7f7800ff05455400451f676e00ff15555500551fff7f800000555540001ff76cecc015555454401cff7bfbf004455555501fff6eeeec15555555541fffffffff00005555551ffff7777715555555550eeeff7f7f15554545451bfbff677f054555555500e6ffff000055405500003ffff7400015555540000efcff7000054445500003ffff6c000155555400007fffff00000000550000000ff7000000055500000000ff000000004500000000ff0000000055,
  0xa8aa8028a1ecedc03fe0aaaaa00aa1ffeff00ff00aaaaaa801feed9dfc00aaaa8a8a019fef7f7f0088aaaaaa81ffedddddc0aaaaaaaaa1fffffffff0000aaaaaa1fffeeeeee0aaaaaaaaa1dddfefefe0aaa8a8a8a17f7fecefe0a8aaaaaaa0dcdfffeff00aa80aa80007fffeec0002aaaaaa0001df9fef0000a888aa80007fffedc0002aaaaaa0000ffffff00000000aa0000003fee0000000aaa0000000dfe000000028a00000003fe00000000aa00000000ff,
  0x1d9db80ffc15555405541ffdfefdff01555555011fddb3bf80155551514013fdefefe011155555501ffdbbbbb815555555541fffffffff00015555551fffdddddc15555555541bbbfdfdfc15551515140feffd9dfc15155555541b9bfffdff155501550100ffffdd800055555540003bf3fde00015111550000ffffdb800055555540001ffffff0000000155000000ffdc00000055540000003bfc00000015140000000ffc000000055400000001ff0000000001,
  0xaaaaa0aaa1ffbfdfbff02aaaaaa021fbb677f030aaaa2a28007fbdfdfc0022aaaaaa01ffb7777700aaaaaaaaa1fffffffff0002aaaaaa1fffbbbbbb0aaaaaaaa81777fbfbf80aaa2a2a281fdffb3bf80a2aaaaaaa1737fffbff0aaa02aa021dffffbb0300aaaaaa800077e7fbc0002a222aa0001ffffb70000aaaaaaa0003ffffff00000002aa000003ffbb000000aaa800000077f80000002a280000001ff80000000aaa00000003ff00000000020000000003,
  0x1ff7fbf7ff05555554051f76cefe0f15554545050ff7bfbf8004555555401ff6eeeeec15555555541fffffffff00055555551fff77777715555555550eeff7f7f015545454501fbff677f414555555540e6ffff7ff15540554051bffff760f055555550500efcff7800054445540003ffff6ec00155555540007ffffff000000055500000fff770000055555000000eff000000054500000003ff4000000155400000007ff0000000005000000000f0000000005,
  0xaaaaaa80a1eed9dfc3e0aaa8a8a0a1fef7f7f0f08aaaaaaa81feddddddc0aaaaaaaaa1fffffffff000aaaaaaa1ffeeeeeee0aaaaaaaaa1ddfefefef0aa8a8a8a81f7fecefec08aaaaaaaa1cdfffefff0aa80aa80a17fffeec3e0aaaaaaa0a0ddf9fef0f00a888aaa8007fffeddc002aaaaaaa000fffffff0000000aaa00003ffeee00000aaaaa00000ddfef000000a8a80000007fec0000002aaa0000000fff000000000a000000003e000000000a000000000f,
  0x1ddb3bf8fc15551514541fdefefedf11555555511fdbbbbbb815555555541fffffffff00155555551ffddddddc15555555541bbfdfdfdf15515151511effd9dfd8115555555419bfffdfff15501550150ffffdd8fc15555554541bbf3fdedf055111555100ffffdbb80055555554001fffffff00000015550000fffddc000055555400001bbfdf0000055151000000ffd800000055540000001fff000000001500000000fc0000000054000000001f0000000001,
  0xaaa2a2aaa1fbdfdfdbf02aaaaaaa21fb77777730aaaaaaaaa1fffffffff002aaaaaaa1ffbbbbbbb0aaaaaaaaa177fbfbfbf0aa2a2a2a21dffb3bfb302aaaaaaaa137fffbfff0aa02aa02a1ffffbb3fb0aaaaaaaaa177e7fbdbf0aa222aaa201ffffb77300aaaaaaaa003fffffff0000002aaa0003fffbbb0000aaaaaa0000377fbf00000aa2a2000001ffb3000000aaaa0000003fff000000002a00000003fb00000000aa000000003f00000000020000000003,
  0x1f7bfbfb7f05555555451f6eeeeee715555555551fffffffff00555555551ff777777715555555550eff7f7f7f15454545451bff677f67055555555506ffff7fff15405540551ffff767f715555555550efcff7b7f154445554503ffff6ee70155555555007fffffff00000055550007fff777000155555500006eff7f0000154545000003ff6700000155550000007fff000000005500000007f70000000155000000007f000000000500000000070000000001
]

def strip64Trace : List ℕ := [
  0x1,
  0x200000000030000000001,
  0xc0000000004000000000700000000020000000003,
  0x28000000001c000000000a000000000f000000000500000000070000000005,
  0xf0000000005000000000380000000014000000001f000000000a000000000e000000000a000000000f,
  0x22000000001f000000000a00000000070000000002a000000003f0000000015000000001c0000000014000000001f0000000011,
  0xcc0000000044000000003f0000000015000000000ec0000000054000000007f000000002a000000003b000000002a000000003f00000000220000000033,
  0x2a800000001fc000000008a000000007f000000002a800000001dc00000000aa00000000ff000000005500000000770000000055000000007f0000000045000000007f0000000055,
  0xff0000000055000000003f8000000011400000000fe0000000055000000003b8000000015400000001ff00000000aa00000000ee00000000aa00000000fe000000008a00000000fe00000000aa00000000ff,
  0x20200000001ff00000000aa000000007f0000000022800000001fc00000000aa0000000077000000002aa00000003ff000000015500000001dc000000015400000001fc000000011400000001fc000000015400000001ff0000000101,
  0xc0c000000040400000003ff000000015500000000fe0000000045000000003f8000000015400000000eec000000055400000007ff00000002aa00000003bb00000002a800000003f8000000022800000003f800000002aa00000003ff00000002020000000303,
  0x28280000001c3c000000080a00000007ff00000002aa00000001fd000000008a000000007f000000002aa80000001ddc0000000aaa0000000fff00000005550000000777000000055500000007f0000000045000000007f4000000055400000007ff0000000405000000070f0000000505,
  0xf0f000000050500000003cf800000010140000000fff000000055500000003fb000000011500000000fef000000055500000003bb800000015540000001fff0000000aaa0000000eee0000000aaa0000000fef00000008a80000000fec0000000aaa0000000fff000000080a0000000f3e0000000a0a0000000f0f,
  0x22220000001f3f0000000aaa00000007ff0000000202a0000001fff0000000aaa00000007f6000000022a20000001fdf0000000aaa000000077700000002aaa0000003fff00000015550000001ddc00000015540000001fdf00000011510000001fd800000015540000001fff00000010150000001ffc00000015540000001f3f0000001111,
  0xcccc00000044440000003e7f00000015550000000ffec00000040540000003fff00000015550000000fecc00000045440000003fbf00000015550000000eeec00000055540000007fff0000002aaa0000003bbb0000002aaa0000003fbf00000022a20000003fb30000002aaa0000003fff000000202a0000003ffb0000002aaa0000003e7f00000022220000003333,
  0x2aaa8000001fffc000000888a0000007cff0000002aaa8000001ffdc00000080aa0000007fff0000002aaa8000001fd9c0000008a8a0000007f7f0000002aaa8000001dddc000000aaaa000000ffff0000005555000000777700000055550000007f7f00000045450000007f6700000055550000007fff00000040550000007ff700000055550000007cff00000044450000007fff0000005555,
  0xffff00000055550000003fff80000011114000000f9fe00000055550000003ffb80000010154000000fffe00000055550000003fb380000011514000000fefe00000055550000003bbb80000015554000001ffff000000aaaa000000eeee000000aaaa000000fefe0000008a8a000000fece000000aaaa000000fffe00000080aa000000ffee000000aaaa000000f9fe000000888a000000fffe000000aaaa000000ffff,
  0x20002000001ffff000000aaaa0000007fff00000022228000001f3fc000000aaaa0000007ff7000000202a8000001fffc000000aaaa0000007f6700000022a28000001fdfc000000aaaa00000077770000002aaaa000003ffff0000015555000001dddc0000015554000001fdfc0000011514000001fd9c0000015554000001fffc0000010154000001ffdc0000015554000001f3fc0000011114000001fffc0000015554000001ffff0000010001,
  0x40004000003ffff0000015555000000fffe00000044450000003e7f80000015554000000ffee00000040550000003fff80000015554000000fece00000045450000003fbf80000015554000000eeeec0000055554000007ffff000002aaaa000003bbbb000002aaa8000003fbf80000022a28000003fb38000002aaa8000003fff800000202a8000003ffb8000002aaa8000003e7f80000022228000003fff8000002aaaa000003ffff00000200020000030003,
  0x7ffff000002aaaa000001fffd000000888a0000007cff0000002aaa8000001ffdc00000080aa0000007fff0000002aaa8000001fd9c0000008a8a0000007f7f0000002aaaa800001ddddc00000aaaaa00000fffff000005555500000777770000055555000007f7f00000045450000007f6700000055550000007fff00000040550000007ff700000055550000007cff00000044450000007fff40000055554000007ffff0000040005000007000f0000050005,
  0x55555000003fffb0000011115000000f9fe00000055550000003ffb80000010154000000fffe00000055550000003fb380000011514000000fefef0000055555000003bbbb8000015555400001fffff00000aaaaa00000eeeee00000aaaaa00000fefef000008a8a000000fece000000aaaa000000fffe00000080aa000000ffee000000aaaa000000f9fe000000888a800000fffec00000aaaaa00000fffff000008000a00000f003e00000a000a00000f000f,
  0x7fff6000002222a000001f3fd000000aaaa0000007ff7000000202a8000001fffc000000aaaa0000007f6700000022a2a200001fdfdf00000aaaaa0000077777000002aaaaa00003fffff000015555500001ddddc000015555400001fdfdf000011515100001fd9c0000015554000001fffc0000010154000001ffdc0000015554000001f3fd0000011115000001fffd8000015555400001fffff000010001500001f00fc000015005400001f003f0000110011,
  0x44454000003e7fb0000015555000000ffee00000040550000003fff80000015554000000fececc000045454400003fbfbf000015555500000eeeeec000055555400007fffff00002aaaaa00003bbbbb00002aaaaa00003fbfbf000022a2a200003fb3b300002aaa8000003fff800000202a8000003ffb8000002aaaa000003e7fb000002222a000003fffb000002aaaaa00003fffff000020002a00003f03fb00002a00aa00003e007f00002200220000330033,
  0x7cff7000002aaaa000001ffdd00000080aa0000007fff0000002aaaaa80001fd9dfc00008a8a8a00007f7f7f00002aaaaa80001dddddc0000aaaaaa0000ffffff00005555550000777777000055555500007f7f7f000045454500007f677f000055555500007fff00000040550000007ff740000055554000007cff70000044455000007fff6c000055555400007fffff000040005500007f0ff7000055055500007c00ff000044004500007f00ff0000550055,
  0x55555000003ffbb0000010155000000fffeff000055555500003fb3bf800011515140000fefefe000055555500003bbbbb800015555540001ffffff0000aaaaaa0000eeeeee0000aaaaaa0000fefefe00008a8a8a0000fecefe0000aaaaaa0000fffeff000080aa800000ffeec00000aaaaa00000f9fef00000888aa80000fffedc0000aaaaaa0000ffffff00008000aa0000ff3fee0000aa0aaa0000fb0dfe00008a028a0000ff03fe0000aa00aa0000ff00ff,
  0x7ff7600000202aa020001fffdff0000aaaaaa00007f677f000022a2a280001fdfdfc0000aaaaaa000077777700002aaaaaa0003ffffff00015555550001dddddc00015555540001fdfdfc00011515140001fd9dfc00015555540001fffdff00010155010001ffdd8000015555400001f3fde000011115500001fffdb800015555540001ffffff00010001550001ffffdc00015555540001f73bfc00011515140001ff0ffc00015505540001ff03ff0001010101,
  0x40554040003fffbff00015555550000fecefe000045454500003fbfbf800015555540000eeeeeec00055555540007ffffff0002aaaaaa0003bbbbbb0002aaaaa80003fbfbf800022a2a280003fb3bf80002aaaaaa0003fffbff000202aa020003ffbb030002aaaa800003e7fbc00002222aa00003fffb700002aaaaaa0003ffffff00020002aa0003ffffbb0002aaaaa80003ee77f800022a2a280003fe1ff80002aa0aaa0003fe07ff00020202020003030303,
  0x7fff7ff0002aaaaaa0001fd9dfd00008a8a8a00007f7f7f00002aaaaaa8001ddddddc000aaaaaaa000fffffff0005555555000777777700055555550007f7f7f000045454500007f677f400055555540007fff7ff00040554050007ff760f00055555050007cff78000044455400007fff6ec00055555540007ffffff00040005550007ffff7700055555550007dceff000045454500007fc3ff400055415540007fc0fff000404040500070f0f0f0005050505,
  0x55555550003fb3bfb00011515150000fefefef00055555550003bbbbbb80015555554001fffffff000aaaaaaa000eeeeeee000aaaaaaa000fefefef0008a8a8a8000fecefec000aaaaaaa000fffefff00080aa80a000ffeec3e000aaaaa0a000f9fef0f000888aaa8000fffeddc000aaaaaaa000fffffff0008000aaa000ffffeee000aaaaaaa000fb9dfef0008a8a8a8000ff87fec000aa82aaa000ff81fff00080a280a000f3f3f3e000a0a0a0a000f0f0f0f,
  0x7f677f600022a2a2a2001fdfdfdf000aaaaaaa00077777770002aaaaaaa003fffffff0015555555001ddddddc0015555554001fdfdfdf0011515151001fd9dfd80015555554001fffdfff0010155015001ffdd8fc0015555454001f3fdedf0011115551001fffdbb80015555554001fffffff0010001555001ffffddc0015555554001f73bfdf0011515151001ff0ffd80015505554001ff4bfff0010145015001ffffffc0015555554001f3f3f3f0011111111,
  0x45454544003fbfbfbf0015555555000eeeeeeec0055555554007fffffff002aaaaaaa003bbbbbbb002aaaaaaa003fbfbfbf0022a2a2a2003fb3bfb3002aaaaaaa003fffbfff00202aa02a003ffbb3fb002aaaaaaa003e7fbdbf002222aaa2003fffb773002aaaaaaa003fffffff0020002aaa003ffffbbb002aaaaaaa003ee77fbf0022a2a2a2003fe1ffb3002aaaaaaa003fef7fff002028a02a003ffffffb002aaaaaaa003e7e7e7f00222222220033333333,
  0x7f7f7f7f002aaaaaaa801dddddddc00aaaaaaaa00ffffffff005555555500777777770055555555007f7f7f7f0045454545007f677f670055555555007fff7fff0040554055007ff767f70055555555007cff7b7f0044455545007fff6ee70055555555007fffffff0040005555007ffff7770055555555007dceff7f0045454545007fdbff670055555555007fdeffff0040514055007ffffff70055555555007cfcfcff0044444445007fffffff0055555555,
  0x55555555003bbbbbbb8015555555401ffffffff00aaaaaaaa00eeeeeeee00aaaaaaaa00fefefefe008a8a8a8a00fecefece00aaaaaaaa00fffefffe0080aa80aa00ffeecfee00aaaaaaaa00f9fef6fe00888aaa8a00fffeddce00aaaaaaaa00fffffffe008000aaaa00ffffeeee00aaaaaaaa00fb9dfefe008a8a8a8a00ffb7fece00aaaaaaaa00ffbdfffe0080a280aa00ffffffee00aaaaaaaa00f9f9f9fe008888888a00fffffffe00aaaaaaaa00ffffffff,
  0x77777777002aaaaaaaa03ffffffff015555555501dddddddc015555555401fdfdfdfc011515151401fd9dfd9c015555555401fffdfffc010155015401ffdd9fdc015555555401f3fdedfc011115551401fffdbb9c015555555401fffffffc010001555401ffffdddc015555555401f73bfdfc011515151401ff6ffd9c015555555401ff7bfffc010145015401ffffffdc015555555401f3f3f3fc011111111401fffffffc015555555401ffffffff0000000001,
  0x55555555407ffffffff02aaaaaaaa03bbbbbbbb02aaaaaaa803fbfbfbf8022a2a2a2803fb3bfb3802aaaaaaa803fffbfff80202aa02a803ffbb3fb802aaaaaaa803e7fbdbf802222aaa2803fffb773802aaaaaaa803fffffff8020002aaa803ffffbbb802aaaaaaa803ee77fbf8022a2a2a2803fedffb3802aaaaaaa803fef7fff802028a02a803ffffffb802aaaaaaa803e7e7e7f8022222222803fffffff802aaaaaaaa03ffffffff00000000020000000003,
  0xfffffffff05555555550777777777055555555507f7f7f7f0045454545007f677f670055555555007fff7fff0040554055007ff767f70055555555007cff7b7f0044455545007fff6ee70055555555007fffffff0040005555007ffff7770055555555007dceff7f0045454545007fdbff670055555555007fdeffff0040514055007ffffff70055555555007cfcfcff0044444445007fffffff4055555555407ffffffff0000000005000000000f0000000005,
  0xaaaaaaaaa0eeeeeeeee0aaaaaaaaa0fefefefef08a8a8a8a00fecefece00aaaaaaaa00fffefffe0080aa80aa00ffeecfee00aaaaaaaa00f9fef6fe00888aaa8a00fffeddce00aaaaaaaa00fffffffe008000aaaa00ffffeeee00aaaaaaaa00fb9dfefe008a8a8a8a00ffb7fece00aaaaaaaa00ffbdfffe0080a280aa00ffffffee00aaaaaaaa00f9f9f9fe008888888a80fffffffec0aaaaaaaaa0fffffffff000000000a000000003e000000000a000000000f,
  0x1ddddddddc15555555541fdfdfdfdf11515151511fd9dfd9c015555555401fffdfffc010155015401ffdd9fdc015555555401f3fdedfc011115551401fffdbb9c015555555401fffffffc010001555401ffffdddc015555555401f73bfdfc011515151401ff6ffd9c015555555401ff7bfffc010145015401ffffffdc015555555401f3f3f3fd011111111501fffffffd815555555541fffffffff000000001500000000fc0000000054000000003f0000000011,
  0xaaaaaaaaa1fbfbfbfbf02a2a2a2a21fb3bfb3b30aaaaaaa801fffbfff80002aa02a801ffbb3fb800aaaaaaa801e7fbdbf800222aaa2801fffb773800aaaaaaa801fffffff8000002aaa801ffffbbb800aaaaaaa801ee77fbf8002a2a2a2801fedffb3800aaaaaaa801fef7fff800028a02a801ffffffb800aaaaaaaa01e7e7e7fb002222222a01fffffffb00aaaaaaaaa1fffffffff000000002a00000003fb00000000aa000000007f00000000220000000033,
  0x1f7f7f7f7f05454545451f677f677f15555555551fff7fff0000554055001ff767f70015555555001cff7b7f0004455545001fff6ee70015555555001fffffff0000005555001ffff7770015555555001dceff7f0005454545001fdbff670015555555001fdeffff0000514055001ffffff74015555555401cfcfcff7004444445501fffffff6c15555555541fffffffff00000000550000000ff7000000055500000000ff000000004500000000ff0000000055,
  0xa8a8a8a8a1ecefecefe0aaaaaaaaa1ffefffeff00aa80aa001feecfee000aaaaaaa0019fef6fe00088aaa8a001ffeddce000aaaaaaa001ffffffe000000aaaa001fffeeee000aaaaaaa001b9dfefe000a8a8a8a001fb7fece000aaaaaaa001fbdfffe0000a280aa801fffffeec00aaaaaaaa019f9f9fef00888888aa81ffffffedc0aaaaaaaaa1fffffffff00000000aa0000003fee0000000aaa0000000dfe000000028a00000003fe00000000aa00000000ff,
  0x1d9dfd9dfc15555555541ffdfffdff01550155011fdd9fdc00155555540013fdedfc0011155514001ffdbb9c0015555554001ffffffc0000015554001fffdddc001555555400173bfdfc0015151514001f6ffd9c0015555554001f7bfffd0001450155001fffffdd80155555554013f3f3fde011111115501ffffffdb815555555541fffffffff0000000155000000ffdc00000055540000003bfc00000015140000000ffc000000055400000003ff0000000101,
  0xaaaaaaaaa1ffbfffbff02aa02aa021fbb3fbb030aaaaaa80007fbdbf800022aaa28001ffb7738000aaaaaa8001ffffff8000002aaa8001fffbbb8000aaaaaa8000e77fbf8000a2a2a28001edffb38000aaaaaaa001ef7fffb00028a02aa001fffffbb000aaaaaaa8007e7e7fbc00222222aa01ffffffb700aaaaaaaaa1fffffffff00000002aa000003ffbb000000aaa800000077f80000002a280000001ff80000000aaa00000007ff00000002020000000303,
  0x1ff7fff7ff05540554051f767f770f15555555050ff7b7f00004555450001ff6ee700015555550001ffffff00000055550001fff77700015555550001ceff7f00014545450001dbff6740015555554001deffff70005140555001fffff760015555555000fcfcff78004444455401ffffff6ec15555555541fffffffff000000055500000fff770000055555000000eff000000054500000003ff400000015540000000fff00000004050000000f0f0000000505,
  0xaa80aa80a1eecfeef3e0aaaaaaa0a1fef6fef0f08aaa8a0001feddce0000aaaaaa0001fffffe000000aaaa0001ffeeee0000aaaaaa00019dfefe00008a8a8a8001b7fecec000aaaaaaa001bdfffef000a280aaa001ffffeed000aaaaaaa001f9f9fef00088888aaa81fffffeddc0aaaaaaaaa1fffffffff0000000aaa00003ffeee00000aaaaa00000ddfef000000a8a80000007fec0000002aaa0000001fff000000280a0000003f3e0000000a0a0000000f0f,
  0x1dd9fddffc15555555541fdedfdf3f11555151111fdbb9c00015555540001fffffc00000155540001ffdddc000155555400013bfdfd000115151500016ffd9d800155555540017bfffdf0014501555001ffffddb0015555555001f3f3fdef011111155501fffffdbb815555555541fffffffff00000015550000fffddc000055555400003bbfdf0000155151000000ffd80000005554000000bfff0000005015000000fffc00000055540000003f3f0000001111,
  0xaaaaaaaaa1fbdbfbe7f02aaa2a2221fb773b3330aaaaa80001fffff8000002aaa80001ffbbb80000aaaaaa000077fbfb00002a2a2a0000dffb3b0000aaaaaaa000f7fffbf0008a02aaa001ffffbb6000aaaaaaa201e7e7fbdf0022222aaa01fffffb7700aaaaaaaaa1fffffffff0000002aaa0003fffbbb0000aaaaaa0000777fbf00002aa2a200003dffb3000002aaaa0000037fff000002a02a000003fffb000000aaaa0000007e7f00000022220000003333,
  0x1f7b7f7cff05554544451f6ee77fff15555555551fffff000000555500001ff777400015555540000eff7f700005454550001bff676c0015555554001effff7f0011405555001ffff76cc015555554401cfcff7bf004444555501fffff6eec15555555541fffffffff0000005555000ffff77700055555550000eeff7f00005545450000fbff670000455555000006ffff000005405500000ffff70000055555000000fcff0000004445000000ffff0000005555,
  0xaaa8a888a1eddcefffe0aaaaaaaaa1ffffeffff00aaaa80001feeeec0000aaaaaa0001dfefef0000a8a8aa80017fecedc000aaaaaaa001dfffeff000280aaaa801fffeed9c00aaaaaa8a019f9fef7f008888aaaa81ffffedddc0aaaaaaaaa1fffffffff000000aaaa003fffeeee000aaaaaaa000dddfefe0002aa8a8a0003f7fece00008aaaaa0000cdfffe00002a80aa00003fffee00000aaaaa00000df9fe000002888a000003fffe000000aaaa000000ffff,
  0x1dbb9dfffc15555555541ffffdffff01555500011fdddd800015555540001bfdfde00015151550000ffd9db80015555554001bfffdfe0005015555001fffddb380155555514013f3fdefe011111555501ffffdbbb815555555541fffffffff000001555500ffffdddc0055555554003bbbfdfc0015551514000feffd9c000515555400039bfffc00015501540000ffffdc000055555400003bf3fc000015111400000ffffc0000055554000001ffff0000000001,
  0xaaaaaaaaa1ffffbffff02aaaa00021fbbbb00030aaaaa800017fbfbc0000a2a2aa0001ffb3b70000aaaaaa80017fffbfc000a02aaaa001fffbb67000aaaaaa28007e7fbdfc002222aaaa01ffffb77700aaaaaaaaa1fffffffff000002aaaa03ffffbbbb00aaaaaaa8007777fbf8002aaa2a28001fdffb38000a2aaaa8000737fff80002aa02a80001ffffb80000aaaaa8000077e7f800002a222800001ffff800000aaaaa000003ffff00000000020000000003,
  0x1ffff7ffff05555400051f7776000f15555500050ff7f7800014545540001ff676e00015555550000ffff7f80014055554001fff76ce0015555545000fcff7bf8004445555401ffff6eeec15555555541fffffffff00000555550fffff7777055555555500eeeff7f00055545450003fbff6700014555550000e6ffff000055405500003ffff7000015555500000efcff0000054445000003ffff40000155554000007ffff0000000005000000000f0000000005,
  0xaaaa8000a1eeeec003e0aaaaa000a1fefef000f08a8aa80001fecedc0000aaaaaa0001fffeff000080aaaa8001ffeed9c000aaaaa8a001f9fef7f000888aaaaa81fffeddddc0aaaaaaaaa1fffffffff00000aaaaa1ffffeeeee0aaaaaaaaa0ddddfefef00aaa8a8a0007f7fece00028aaaaa0001cdfffe0000aa80aa00007fffee00002aaaaa00001df9fe00000a888a800007fffec00002aaaaa00000fffff000000000a000000003e000000000a000000000f,
  0x1dddd800fc15555400541fdfde003f11515500111fd9db800015555540001fffdfe00010155550001ffddb380015555514001f3fdefef011115555501fffdbbbb815555555541fffffffff00001555551ffffddddc15555555541bbbbfdfdf155551515100feffd9c000515555400039bfffc00015501540000ffffdc000055555400003bf3fd000015111500000ffffd8000055555400001fffff000000001500000000fc0000000054000000003f0000000011,
  0xaaaa800aa1fbfbc007f02a2aa00221fb3b700330aaaaa80001fffbfc000002aaaa0001ffbb670000aaaaa2a201e7fbdfdf00222aaaaa01fffb777700aaaaaaaaa1fffffffff00002aaaaa1ffffbbbbb0aaaaaaaaa17777fbfbf0aaaa2a2a21dfdffb3b300a2aaaa8000737fff80002aa02a80001ffffb80000aaaaaa000077e7fb00002a222a00001ffffb00000aaaaaa00003fffff000000002a00000003fb00000000aa000000007f00000000220000000033,
  0x1f7f7800ff05455400451f676e00ff15555500551fff7f800000555540001ff76cecc015555454401cff7bfbf004455555501fff6eeeec15555555541fffffffff00005555551ffff7777715555555550eeeff7f7f15554545451bfbff677f054555555500e6ffff000055405500003ffff7400015555540000efcff7000054445500003ffff6c000155555400007fffff00000000550000000ff7000000055500000000ff000000004500000000ff0000000055,
  0xa8aa8028a1ecedc03fe0aaaaa00aa1ffeff00ff00aaaaaa801feed9dfc00aaaa8a8a019fef7f7f0088aaaaaa81ffedddddc0aaaaaaaaa1fffffffff0000aaaaaa1fffeeeeee0aaaaaaaaa1dddfefefe0aaa8a8a8a17f7fecefe0a8aaaaaaa0dcdfffeff00aa80aa80007fffeec0002aaaaaa0001df9fef0000a888aa80007fffedc0002aaaaaa0000ffffff00000000aa0000003fee0000000aaa0000000dfe000000028a00000003fe00000000aa00000000ff,
  0x1d9db80ffc15555405541ffdfefdff01555555011fddb3bf80155551514013fdefefe011155555501ffdbbbbb815555555541fffffffff00015555551fffdddddc15555555541bbbfdfdfc15551515140feffd9dfc15155555541b9bfffdff155501550100ffffdd800055555540003bf3fde00015111550000ffffdb800055555540001ffffff0000000155000000ffdc00000055540000003bfc00000015140000000ffc000000055400000001ff0000000001,
  0xaaaaa0aaa1ffbfdfbff02aaaaaa021fbb677f030aaaa2a28007fbdfdfc0022aaaaaa01ffb7777700aaaaaaaaa1fffffffff0002aaaaaa1fffbbbbbb0aaaaaaaa81777fbfbf80aaa2a2a281fdffb3bf80a2aaaaaaa1737fffbff0aaa02aa021dffffbb0300aaaaaa800077e7fbc0002a222aa0001ffffb70000aaaaaaa0003ffffff00000002aa000003ffbb000000aaa800000077f80000002a280000001ff80000000aaa00000003ff00000000020000000003,
  0x1ff7fbf7ff05555554051f76cefe0f15554545050ff7bfbf8004555555401ff6eeeeec15555555541fffffffff00055555551fff77777715555555550eeff7f7f015545454501fbff677f414555555540e6ffff7ff15540554051bffff760f055555550500efcff7800054445540003ffff6ec00155555540007ffffff000000055500000fff770000055555000000eff000000054500000003ff4000000155400000007ff0000000005000000000f0000000005,
  0xaaaaaa80a1eed9dfc3e0aaa8a8a0a1fef7f7f0f08aaaaaaa81feddddddc0aaaaaaaaa1fffffffff000aaaaaaa1ffeeeeeee0aaaaaaaaa1ddfefefef0aa8a8a8a81f7fecefec08aaaaaaaa1cdfffefff0aa80aa80a17fffeec3e0aaaaaaa0a0ddf9fef0f00a888aaa8007fffeddc002aaaaaaa000fffffff0000000aaa00003ffeee00000aaaaa00000ddfef000000a8a80000007fec0000002aaa0000000fff000000000a000000003e000000000a000000000f,
  0x1ddb3bf8fc15551514541fdefefedf11555555511fdbbbbbb815555555541fffffffff00155555551ffddddddc15555555541bbfdfdfdf15515151511effd9dfd8115555555419bfffdfff15501550150ffffdd8fc15555554541bbf3fdedf055111555100ffffdbb80055555554001fffffff00000015550000fffddc000055555400001bbfdf0000055151000000ffd800000055540000001fff000000001500000000fc0000000054000000001f0000000001,
  0xaaa2a2aaa1fbdfdfdbf02aaaaaaa21fb77777730aaaaaaaaa1fffffffff002aaaaaaa1ffbbbbbbb0aaaaaaaaa177fbfbfbf0aa2a2a2a21dffb3bfb302aaaaaaaa137fffbfff0aa02aa02a1ffffbb3fb0aaaaaaaaa177e7fbdbf0aa222aaa201ffffb77300aaaaaaaa003fffffff0000002aaa0003fffbbb0000aaaaaa0000377fbf00000aa2a2000001ffb3000000aaaa0000003fff000000002a00000003fb00000000aa000000003f00000000020000000003,
  0x1f7bfbfb7f05555555451f6eeeeee715555555551fffffffff00555555551ff777777715555555550eff7f7f7f15454545451bff677f67055555555506ffff7fff15405540551ffff767f715555555550efcff7b7f154445554503ffff6ee70155555555007fffffff00000055550007fff777000155555500006eff7f0000154545000003ff6700000155550000007fff000000005500000007f70000000155000000007f000000000500000000070000000001
]

lemma earlyTrace_ok :
    checkTimeChain (fun t st => applyWall t (freeStep st)) 1 earlyTrace = true := by
  rfl

lemma freeTrace_ok :
    checkTimeChain (fun _ st => freeStep st) 1 freeTrace = true := by
  rfl

lemma lateTrace_ok :
    checkTimeChain (fun j st => lateStep (38 - j) st) 1 lateTrace = true := by
  rfl

lemma strip64Trace_ok :
    checkTimeChain (stripStep 64) 1 strip64Trace = true := by
  rfl

lemma earlyState_36_eq : earlyState 36 = earlyTrace[36]'(by decide) := by
  have h := timeChain_getElem (fun t st => applyWall t (freeStep st)) earlyState (fun _ => rfl)
    earlyTrace.tail 0 1 36 (by decide) rfl earlyTrace_ok
  rw [Nat.zero_add] at h
  exact h

lemma st37_eq : st37 = freeTrace[0]'(by decide) := by
  unfold st37
  rw [earlyState_36_eq]
  rfl

lemma freeStep_period64 : (freeStep^[64]) st37 = st37 := by
  rw [st37_eq]
  have h := timeChain_getElem (fun _ st => freeStep st)
    (fun j => (freeStep^[j]) (freeTrace[0]'(by decide)))
    (fun j => Function.iterate_succ_apply' freeStep j _)
    freeTrace.tail 0 (freeTrace[0]'(by decide)) 64 (by decide) rfl freeTrace_ok
  have h64 : (freeTrace[0]'(by decide) :: freeTrace.tail)[64]'(by decide) =
      freeTrace[0]'(by decide) := by rfl
  rw [Nat.zero_add] at h
  exact h.trans h64

lemma stPre_eq : (freeStep^[53]) st37 = lateTrace[0]'(by decide) := by
  rw [st37_eq]
  have h := timeChain_getElem (fun _ st => freeStep st)
    (fun j => (freeStep^[j]) (freeTrace[0]'(by decide)))
    (fun j => Function.iterate_succ_apply' freeStep j _)
    freeTrace.tail 0 (freeTrace[0]'(by decide)) 53 (by decide) rfl freeTrace_ok
  have h53 : (freeTrace[0]'(by decide) :: freeTrace.tail)[53]'(by decide) =
      lateTrace[0]'(by decide) := by rfl
  rw [Nat.zero_add] at h
  exact h.trans h53

lemma stFin_eq : stFin = lateTrace[37]'(by decide) := by
  unfold stFin
  rw [stPre_eq]
  have h := timeChain_getElem (fun j st => lateStep (38 - j) st)
    (fun j => lateRun j (lateTrace[0]'(by decide)))
    (fun _ => rfl)
    lateTrace.tail 0 (lateTrace[0]'(by decide)) 37 (by decide) rfl lateTrace_ok
  rw [Nat.zero_add] at h
  exact h

lemma stripState_64_63_eq : stripState 64 63 = strip64Trace[63]'(by decide) := by
  have h := timeChain_getElem (stripStep 64) (stripState 64) (fun _ => rfl)
    strip64Trace.tail 0 1 63 (by decide) rfl strip64Trace_ok
  rw [Nat.zero_add] at h
  exact h

def stFinVal : ℕ := lateTrace[37]'(by decide)
def strip64Val : ℕ := strip64Trace[63]'(by decide)

lemma halfGap_large_count :
    ((List.range 18).filter (fun i => stFinVal.testBit (40 * (i + 18) + 36))).length = 12 := by
  simp only [← fastTestBit_eq]
  decide

lemma halfGap_64_count :
    ((List.range 18).filter (fun i => strip64Val.testBit (40 * (i + 18) + 36))).length = 12 := by
  simp only [← fastTestBit_eq]
  decide

lemma freeStep_iterate_mod64 (q r : ℕ) :
    (freeStep^[64 * q + r]) st37 = (freeStep^[r]) st37 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 64 * (q + 1) + r = (64 * q + r) + 64 by omega, Function.iterate_add_apply,
      freeStep_period64, ih]

lemma stripState_eq_stFin {k : ℕ} (hk : 7 ≤ k) :
    stripState (2 ^ k) (2 ^ k - 1) = stFin := by
  set D := 2 ^ k
  have hD128 : 128 ≤ D := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simpa [D] using this
  have h64 : D = 64 * 2 ^ (k - 6) := by
    have : k = (k - 6) + 6 := by omega
    conv_lhs => rw [show D = 2 ^ k from rfl, this, pow_add]
    ring
  have hq : 2 ≤ 2 ^ (k - 6) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k - 6 by omega)
    simpa using this
  have hearly : ∀ t : ℕ, t ≤ 36 → stripState D t = earlyState t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [stripState, stripStep, earlyState]
      rw [if_pos ht, if_neg (by omega), ih (by omega)]
  have h37 : stripState D 37 = st37 := by
    have hstep : ∀ n, stripState D (n + 1) = stripStep D (n + 1) (stripState D n) := fun _ => rfl
    rw [hstep 36, hearly 36 le_rfl]
    unfold st37 stripStep
    rw [if_neg (by decide : ¬ 36 + 1 ≤ 36), if_neg (by omega)]
  have hfree : ∀ j : ℕ, j ≤ D - 75 → stripState D (37 + j) = (freeStep^[j]) st37 := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.add_zero, Function.iterate_zero_apply]; exact h37
    | succ j ih =>
      intro hj
      rw [show 37 + (j + 1) = (37 + j) + 1 by omega]
      simp only [stripState, stripStep]
      rw [if_neg (by omega), if_neg (by omega), ih (by omega), Function.iterate_succ_apply']
  have hpre : stripState D (D - 38) = (freeStep^[53]) st37 := by
    have h := hfree (D - 75) le_rfl
    rw [show 37 + (D - 75) = D - 38 by omega] at h
    rw [h, show D - 75 = 64 * (2 ^ (k - 6) - 2) + 53 by omega, freeStep_iterate_mod64]
  have hlate : ∀ j : ℕ, j ≤ 37 →
      stripState D (D - 38 + j) = lateRun j ((freeStep^[53]) st37) := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.add_zero]; exact hpre
    | succ j ih =>
      intro hj
      rw [show D - 38 + (j + 1) = (D - 38 + j) + 1 by omega]
      simp only [stripState, stripStep, lateRun]
      have h1 : D - (D - 38 + j + 1) = 38 - (j + 1) := by omega
      rw [if_neg (by omega), if_pos (by omega), h1, ih (by omega)]
  have hfin := hlate 37 le_rfl
  rw [show D - 38 + 37 = D - 1 by omega] at hfin
  unfold stFin
  exact hfin

lemma gap_count_24 {k : ℕ} (hk : 6 ≤ k) :
    let D := 2 ^ k
    ((Finset.Ico (D - 36) D).filter
      (fun x => rowSite (2 * D - 36) x ∈ onAfter (2 * D - 1))).card = 24 := by
  intro D
  have hD64 : 64 ≤ D := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simpa [D] using this
  have hsplit : Finset.Ico (D - 36) D = Finset.Ico (D - 36) (D - 18) ∪ Finset.Ico (D - 18) D := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico (D - 36) (D - 18)) (Finset.Ico (D - 18) D) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  -- Half-gap count = 12 from stripState_spec
  have hleft : ((Finset.Ico (D - 36) (D - 18)).filter
      (fun x => rowSite (2 * D - 36) x ∈ onAfter (2 * D - 1))).card = 12 := by
    let f : ℕ → ℕ := fun i => D - 19 - i
    have himg : ((Finset.range 18).filter
        (fun i => (stripState D (D - 1)).testBit (40 * (i + 18) + 36) = true)).image f =
        (Finset.Ico (D - 36) (D - 18)).filter
          (fun x => rowSite (2 * D - 36) x ∈ onAfter (2 * D - 1)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, f]
      constructor
      · rintro ⟨i, ⟨hi, hbit⟩, rfl⟩
        refine ⟨by omega, ?_⟩
        have hsp := stripState_spec hk (D - 1) (by omega) (i + 18) 36 (by omega) (by decide) (by omega)
        rw [hbit] at hsp
        have hext := of_decide_eq_true hsp.symm
        unfold extOn at hext
        have hsite : (((D - 1 : ℕ) : ℤ) - ((i + 18 : ℕ) : ℤ),
            (D : ℤ) + ((i + 18 : ℕ) : ℤ) - (36 : ℕ)) = rowSite (2 * D - 36) (D - 19 - i) := by
          simp only [rowSite]; ext <;> omega
        rw [hsite, show D + (D - 1) = 2 * D - 1 by omega] at hext
        exact hext.2
      · rintro ⟨⟨hx1, hx2⟩, hmem⟩
        refine ⟨D - 19 - x, ⟨by omega, ?_⟩, by omega⟩
        have hsp := stripState_spec hk (D - 1) (by omega) (D - 19 - x + 18) 36
          (by omega) (by decide) (by omega)
        rw [hsp]
        apply decide_eq_true
        unfold extOn
        have hsite : (((D - 1 : ℕ) : ℤ) - ((D - 19 - x + 18 : ℕ) : ℤ),
            (D : ℤ) + ((D - 19 - x + 18 : ℕ) : ℤ) - (36 : ℕ)) = rowSite (2 * D - 36) x := by
          simp only [rowSite]; ext <;> omega
        rw [hsite, show D + (D - 1) = 2 * D - 1 by omega]
        refine ⟨?_, hmem⟩
        simp only [rowSite, hexNorm]
        omega
    rw [← himg, Finset.card_image_of_injOn]
    · have hlist : ((Finset.range 18).filter
          (fun i => (stripState D (D - 1)).testBit (40 * (i + 18) + 36) = true)).card =
          ((List.range 18).filter
            (fun i => (stripState D (D - 1)).testBit (40 * (i + 18) + 36))).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
        congr 1; ext i; simp
      rw [hlist]
      by_cases hk6 : k = 6
      · have hD64' : D = 64 := by simp [D, hk6]
        have h64eq : stripState D (D - 1) = strip64Val := by
          rw [hD64', show (64 : ℕ) - 1 = 63 from rfl]
          exact stripState_64_63_eq
        rw [h64eq]
        exact halfGap_64_count
      · rw [stripState_eq_stFin (by omega), stFin_eq]
        exact halfGap_large_count
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      dsimp only [f] at hab
      omega
  -- Right half equals left half by swap symmetry!
  have hright : ((Finset.Ico (D - 18) D).filter
      (fun x => rowSite (2 * D - 36) x ∈ onAfter (2 * D - 1))).card = 12 := by
    rw [← hleft]
    let g : ℕ → ℕ := fun x => 2 * D - 37 - x
    have himg : ((Finset.Ico (D - 36) (D - 18)).filter
        (fun x => rowSite (2 * D - 36) x ∈ onAfter (2 * D - 1))).image g =
        (Finset.Ico (D - 18) D).filter
          (fun x => rowSite (2 * D - 36) x ∈ onAfter (2 * D - 1)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, g]
      constructor
      · rintro ⟨x, ⟨⟨hx1, hx2⟩, hmem⟩, rfl⟩
        refine ⟨by omega, ?_⟩
        have hsw : rowSite (2 * D - 36) (2 * D - 37 - x) =
            ((rowSite (2 * D - 36) x).2, (rowSite (2 * D - 36) x).1) := by
          simp only [rowSite]; ext <;> omega
        rw [hsw, swap_mem_onAfter]
        exact hmem
      · rintro ⟨⟨hy1, hy2⟩, hmem⟩
        refine ⟨2 * D - 37 - y, ⟨by omega, ?_⟩, by omega⟩
        have hsw : rowSite (2 * D - 36) (2 * D - 37 - y) =
            ((rowSite (2 * D - 36) y).2, (rowSite (2 * D - 36) y).1) := by
          simp only [rowSite]; ext <;> omega
        rw [hsw, swap_mem_onAfter]
        exact hmem
    rw [← himg, Finset.card_image_of_injOn]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
    dsimp only [g] at hab
    omega
  omega

lemma even_row_decomp {k : ℕ} (hk : 6 ≤ k) :
    a (2 * 2 ^ k - 36) =
      2 * ((Finset.range (2 ^ k - 36)).filter
        (fun x => rowSite (2 ^ k - 36) x ∈ onAfter (2 ^ k - 1))).card + 24 := by
  set D := 2 ^ k
  have hk1 : 1 ≤ k := by omega
  have hD64 : 64 ≤ D := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simpa [D] using this
  have hgen : sampleGeneration (2 * D - 36) = 2 * D := by
    rw [show 2 * D = 2 ^ (k + 1) by simp [D, pow_succ]; ring]
    apply sampleGeneration_eq_of_bounds (k := k)
    · omega
    · simp only [pow_succ]; omega
  unfold a
  rw [hgen]
  have hsplit : Finset.range (2 * D - 36) =
      Finset.range (D - 36) ∪ (Finset.Ico (D - 36) D ∪ Finset.Ico D (2 * D - 36)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hd1 : Disjoint (Finset.range (D - 36))
      (Finset.Ico (D - 36) D ∪ Finset.Ico D (2 * D - 36)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hd2 : Disjoint (Finset.Ico (D - 36) D) (Finset.Ico D (2 * D - 36)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
    Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2)]
  have hleft : (Finset.range (D - 36)).filter
      (fun x => rowSite (2 * D - 36) x ∈ onAfter (2 * D - 1)) =
      (Finset.range (D - 36)).filter
        (fun x => rowSite (D - 36) x ∈ onAfter (D - 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hx => ?_
    have hsite1 : rowSite (2 * D - 36) x = ((x : ℤ), ((D + (D - 37 - x) : ℕ) : ℤ)) := by
      simp only [rowSite]; ext <;> omega
    have hsite2 : rowSite (D - 36) x = ((x : ℤ), ((D - 37 - x : ℕ) : ℤ)) := by
      simp only [rowSite]; ext <;> omega
    rw [hsite1, hsite2, show 2 * D - 1 = D + (D - 1) by omega]
    exact exact_copy_top hk1 (D - 1) (by omega) x (D - 37 - x)
  have hright : ((Finset.Ico D (2 * D - 36)).filter
      (fun x => rowSite (2 * D - 36) x ∈ onAfter (2 * D - 1))).card =
      ((Finset.range (D - 36)).filter
        (fun x => rowSite (D - 36) x ∈ onAfter (D - 1))).card := by
    have himg : ((Finset.range (D - 36)).filter
        (fun x => rowSite (D - 36) x ∈ onAfter (D - 1))).image (fun u => D + u) =
        (Finset.Ico D (2 * D - 36)).filter
          (fun x => rowSite (2 * D - 36) x ∈ onAfter (2 * D - 1)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨u, ⟨hu, hmem⟩, rfl⟩
        refine ⟨by omega, ?_⟩
        have hsite1 : rowSite (2 * D - 36) (D + u) = (((D + u : ℕ) : ℤ), ((D - 37 - u : ℕ) : ℤ)) := by
          simp only [rowSite]; ext <;> omega
        have hsite2 : rowSite (D - 36) u = ((u : ℤ), ((D - 37 - u : ℕ) : ℤ)) := by
          simp only [rowSite]; ext <;> omega
        rw [hsite1, show 2 * D - 1 = D + (D - 1) by omega]
        rw [hsite2] at hmem
        exact (exact_copy_right hk1 (by omega) u (D - 37 - u)).mpr hmem
      · rintro ⟨⟨hx1, hx2⟩, hmem⟩
        refine ⟨x - D, ⟨by omega, ?_⟩, by omega⟩
        have hsite1 : rowSite (2 * D - 36) x =
            (((D + (x - D) : ℕ) : ℤ), ((2 * D - 37 - x : ℕ) : ℤ)) := by
          simp only [rowSite]; ext <;> omega
        have hsite2 : rowSite (D - 36) (x - D) = (((x - D : ℕ) : ℤ), ((2 * D - 37 - x : ℕ) : ℤ)) := by
          simp only [rowSite]; ext <;> omega
        rw [hsite2]
        rw [hsite1, show 2 * D - 1 = D + (D - 1) by omega] at hmem
        exact (exact_copy_right hk1 (by omega) (x - D) (2 * D - 37 - x)).mp hmem
    rw [← himg, Finset.card_image_of_injective _ (fun a b h => by omega)]
  have hgap := gap_count_24 hk
  rw [hleft, hright, hgap]
  omega

lemma part3_eq : ∀ n : ℕ, 1 ≤ n → a (2 ^ (n + 5) - 36) = 23 * 2 ^ n - 24 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    by_cases hn0 : n = 0
    · subst hn0
      have h1 : 2 ^ (0 + 1 + 5) - 36 = 28 := by decide
      have h2 : 23 * 2 ^ (0 + 1) - 24 = 22 := by decide
      rw [h1, h2]
      exact a_28_eq
    · by_cases hn1 : n = 1
      · subst hn1
        have hdec := even_row_decomp (k := 6) le_rfl
        have h28 := row28_count_ge_31 (t := 63) (by decide)
        have h1 : 2 ^ 6 - 36 = 28 := by decide
        have h2 : 2 ^ 6 - 1 = 63 := by decide
        have h3 : 2 ^ (1 + 1 + 5) - 36 = 2 * 2 ^ 6 - 36 := by decide
        have h4 : 23 * 2 ^ (1 + 1) - 24 = 2 * 22 + 24 := by decide
        rw [h1, h2, h28] at hdec
        rw [h3, h4]
        exact hdec
      · have hn2 : 2 ≤ n := by omega
        have hih := ih (by omega)
        have hk : 7 ≤ n + 5 := by omega
        have hdec := even_row_decomp (k := n + 5) (by omega)
        have hD : 128 ≤ 2 ^ (n + 5) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
          simpa using this
        have hgen : sampleGeneration (2 ^ (n + 5) - 36) = 2 ^ (n + 5) := by
          have hpow : 2 ^ (n + 5) = 2 ^ ((n + 4) + 1) := rfl
          rw [hpow]
          apply sampleGeneration_eq_of_bounds (k := n + 4)
          · have : 64 ≤ 2 ^ (n + 4) := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ n + 4 by omega)
              simpa using this
            rw [show 2 ^ (n + 5) = 2 * 2 ^ (n + 4) by rw [show n + 5 = (n + 4) + 1 by omega, pow_succ]; ring]
            omega
          · omega
        have hcard : ((Finset.range (2 ^ (n + 5) - 36)).filter
            (fun x => rowSite (2 ^ (n + 5) - 36) x ∈ onAfter (2 ^ (n + 5) - 1))).card =
            a (2 ^ (n + 5) - 36) := by
          unfold a
          rw [hgen]
        rw [hcard, hih] at hdec
        have hpow_lhs : 2 ^ (n + 1 + 5) - 36 = 2 * 2 ^ (n + 5) - 36 := by
          rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ, Nat.mul_comm]
        have hpow_rhs : 23 * 2 ^ (n + 1) - 24 = 2 * (23 * 2 ^ n - 24) + 24 := by
          have : 2 ≤ 2 ^ n := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n by omega)
            simpa using this
          rw [pow_succ]; omega
        rw [hpow_lhs, hpow_rhs]
        exact hdec

end OMA.P_oeis_a334164_R1_H1

theorem OMA.solution : OMA.R_oeis_a334164_R1.H1 := by
  intro n hn
  exact ⟨OMA.P_oeis_a334164_R1_H1.part1_eq_two hn,
    OMA.P_oeis_a334164_R1_H1.part2_eq hn,
    OMA.P_oeis_a334164_R1_H1.part3_eq n hn⟩


