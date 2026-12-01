import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4`:
no odd primitive abundant number `n = b * q ^ (j + 2) < 10 ^ 21` with `20 ≤ b.factorization 3`,
largest prime `q` coprime to `b`, `5 < n.primeFactors.card`, and `q = (2 * P) / D + 2` exists.

Writing `k = b.factorization 3 ≥ 20`, `b = 3 ^ k * c` (`3 ∤ c`), and `u = c * q ^ (j + 2)`:
1. Abundance of `n` and deficiency of `n / 3` force `A := 3 * σ(u) - 4 * u ≥ 1` and
   `σ(u) < 3 ^ k * A < 3 * σ(u)`. In particular `4 * u ≥ 3 ^ k`, so `3 ^ (2 * k) < 4 * 10 ^ 21`,
   restricting `k ∈ {20, 21, 22}`.
2. Deficiency of `b` and `c`, together with `q ≥ 17`, force `3 * σ(c) < 4 * c`; setting
   `δ := 4 * c - 3 * σ(c) ≥ 1`, the hypothesis `q = (2 * P) / D + 2` becomes
   `q = (4 * 3 ^ k * c) / (3 ^ k * δ + σ(c))`.
3. A purely integer, kernel-verified branch-and-bound search (`decide +kernel`) over all valid
   cofactor factorizations `c` with `3 * σ(c) < 4 * c`, at least `4` prime factors `≥ 5`, and
   abundancy tail bound `> 4 / 3` shows that no such `(k, c, q, j)` satisfies
   `σ(u) < 3 ^ k * A < 3 * σ(u)` and `3 ^ k * u < 10 ^ 21`.
-/

-- Credit: @byenow

namespace OddWeirdHighV3

open Finset ArithmeticFunction
open scoped BigOperators

/- Section 1: Constants and computable branch-and-bound checker -/

private def P3_20 : ℕ := 3486784401
private def P3_21 : ℕ := 10460353203
private def P3_22 : ℕ := 31381059609
private def UMAX20 : ℕ := 286797199079
private def UMAX21 : ℕ := 95599066359
private def UMAX22 : ℕ := 31866355453

/-- All primes in `[5, 977]`. -/
private def primesList : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
   307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
   563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673,
   677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821,
   823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
   967, 971, 977]

private def tailStatusAux (c sc om : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _, _ => 2
  | p :: rest, prod, num, den, m =>
    if Nat.blt UMAX20 (prod * p * p) then
      if Nat.ble 5 (om + m) && Nat.blt (4 * c * den) (3 * sc * num) then
        if Nat.ble 2 m then 2 else if Nat.ble 1 m then 1 else 0
      else 0
    else
      tailStatusAux c sc om rest (prod * p) (num * p) (den * (p - 1)) (m + 1)

private def tailStatus (ps : List ℕ) (c sc om : ℕ) : ℕ :=
  tailStatusAux c sc om ps c 1 1 0

private def checkPowQ (p3k ulim c sc q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, qp, sqp =>
    if Nat.blt ulim (c * qp) then true
    else
      let u := c * qp
      let su := sc * sqp
      let okHere : Bool :=
        if Nat.blt (4 * u) (3 * su) then
          let A := 3 * su - 4 * u
          !(Nat.blt su (p3k * A) && Nat.blt (p3k * A) (3 * su))
        else true
      if okHere then checkPowQ p3k ulim c sc q fuel (qp * q) (sqp * q + 1) else false

private def checkLeafK (p3k ulim c sc qmin delta : ℕ) : Bool :=
  if Nat.blt ulim (c * qmin * qmin) then true
  else
    let q := (4 * p3k * c) / (p3k * delta + sc)
    if Nat.blt q qmin then true
    else checkPowQ p3k ulim c sc q 20 (q * q) (q * q + q + 1)

private def checkLeaf (qmin c sc : ℕ) : Bool :=
  if Nat.blt UMAX20 (c * qmin * qmin) then true
  else if Nat.ble (3 * sc * qmin) (4 * c * (qmin - 1)) then true
  else
    let delta := 4 * c - 3 * sc
    if Nat.blt ((4 * c) / delta) qmin then true
    else if checkLeafK P3_20 UMAX20 c sc qmin delta then
      if checkLeafK P3_21 UMAX21 c sc qmin delta then
        checkLeafK P3_22 UMAX22 c sc qmin delta
      else false
    else false

private def checkPowers (p c sc : ℕ) (cont : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, spe =>
    let c2 := c * pe
    if Nat.blt UMAX20 (c2 * p * p) then true
    else
      let sc2 := sc * spe
      if Nat.ble (4 * c2) (3 * sc2) then true
      else
        if cont c2 sc2 then
          checkPowers p c sc cont fuel (pe * p) (spe * p + 1)
        else false

private def goDfs : List ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | [], _, _, _, _ => false
  | p :: rest, c, sc, om, first =>
    if first then
      let st := tailStatus (p :: rest) c sc om
      if Nat.beq st 0 then true
      else
        let leafOk := if Nat.ble 4 om then checkLeaf p c sc else true
        if !leafOk then false
        else if Nat.beq st 1 then true
        else if Nat.blt UMAX20 (c * p * p * p) then true
        else if checkPowers p c sc (fun c2 sc2 => goDfs rest c2 sc2 (om + 1) true) 20 p (p + 1) then
          goDfs rest c sc om false
        else false
    else
      if Nat.blt UMAX20 (c * p * p * p) then true
      else if Nat.beq (tailStatus (p :: rest) c sc om) 2 then
        if checkPowers p c sc (fun c2 sc2 => goDfs rest c2 sc2 (om + 1) true) 20 p (p + 1) then
          goDfs rest c sc om false
        else false
      else true

/- Section 2: Verification of the prime list gaps -/

private def hasProperDivAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if Nat.blt n (d * d) then false
    else if Nat.beq (n % d) 0 then true
    else hasProperDivAux n fuel (d + 1)

private def checkCompositeRange : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, r =>
    if hasProperDivAux r r 2 then checkCompositeRange count (r + 1) else false

private def checkValidTail : List ℕ → Bool
  | [] => true
  | [p] => Nat.ble 5 p
  | p :: q :: rest =>
    Nat.ble 5 p && Nat.blt p q &&
      checkCompositeRange (q - p - 1) (p + 1) && checkValidTail (q :: rest)

private def ValidPrimeTail : List ℕ → Prop
  | [] => True
  | [p] => 5 ≤ p
  | p :: q :: rest =>
    5 ≤ p ∧ p < q ∧ (∀ r, p < r → r < q → ¬ r.Prime) ∧ ValidPrimeTail (q :: rest)

private lemma not_prime_of_hasProperDivAux {n fuel d : ℕ} (hd : 2 ≤ d)
    (h : hasProperDivAux n fuel d = true) : ¬ n.Prime := by
  induction fuel generalizing d with
  | zero => simp [hasProperDivAux] at h
  | succ fuel ih =>
    unfold hasProperDivAux at h
    split at h
    · contradiction
    · next hlt =>
      split at h
      · next hmod =>
        have hdd : d * d ≤ n := by
          simp [Nat.blt_eq] at hlt
          omega
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa [Nat.beq_eq] using hmod)
        have hdlt : d < n := by nlinarith
        intro hp
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
      · exact ih (by omega) h

private lemma not_prime_of_checkCompositeRange {count start r : ℕ}
    (h : checkCompositeRange count start = true) (hlo : start ≤ r) (hhi : r < start + count) :
    ¬ r.Prime := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    unfold checkCompositeRange at h
    split at h
    · next hdiv =>
      by_cases heq : r = start
      · subst heq
        exact not_prime_of_hasProperDivAux (by omega) hdiv
      · exact ih h (by omega) (by omega)
    · contradiction

private lemma validPrimeTail_of_check {ps : List ℕ} (h : checkValidTail ps = true) :
    ValidPrimeTail ps := by
  match ps with
  | [] => trivial
  | [p] =>
    simp [checkValidTail, Nat.ble_eq] at h
    exact h
  | p :: q :: rest =>
    simp only [checkValidTail, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    rcases h with ⟨⟨⟨hp5, hpq⟩, hcomp⟩, hrest⟩
    refine ⟨hp5, hpq, ?_, validPrimeTail_of_check hrest⟩
    intro r hpr hrq
    exact not_prime_of_checkCompositeRange hcomp (by omega) (by omega)

private lemma checkValidTail_primesList : checkValidTail primesList = true := by
  decide +kernel

private lemma validPrimeTail_primesList : ValidPrimeTail primesList :=
  validPrimeTail_of_check checkValidTail_primesList

private lemma validPrimeTail_ge5 {p : ℕ} {rest : List ℕ} (h : ValidPrimeTail (p :: rest)) :
    5 ≤ p := by
  cases rest with
  | nil => exact h
  | cons q rest' => exact h.1

private lemma validPrimeTail_tail {p : ℕ} {rest : List ℕ} (h : ValidPrimeTail (p :: rest)) :
    ValidPrimeTail rest := by
  cases rest with
  | nil => trivial
  | cons q rest' => exact h.2.2.2

private lemma validPrimeTail_step {p q r : ℕ} {rest : List ℕ}
    (h : ValidPrimeTail (p :: q :: rest)) (hr : r.Prime) (hpr : p < r) : q ≤ r := by
  by_contra hlt
  push Not at hlt
  exact h.2.2.1 r hpr hlt hr

/- Section 3: Arithmetic helpers for `sigma 1` and factor lists -/

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le
    omega

private lemma sigma_three_pow (k : ℕ) : 2 * sigma 1 (3 ^ k) + 1 = 3 * 3 ^ k := by
  have h := sigma_prime_pow_mul_pred_add_one Nat.prime_three k
  rw [pow_succ'] at h
  omega

private lemma sigma_prime_pow_mul_pred_lt {p a e : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hap : a ≤ p) :
    sigma 1 (p ^ e) * (a - 1) < p ^ e * a := by
  have h1 := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h1
  have h2 : sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by omega
  have h3 : p * (a - 1) ≤ (p - 1) * a := by
    have : p * (a - 1) + p = p * a := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have : (p - 1) * a + a = p * a := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have ha1 : 0 < a - 1 := by omega
  have hmul : sigma 1 (p ^ e) * (a - 1) * (p - 1) < p ^ e * a * (p - 1) := calc
    sigma 1 (p ^ e) * (a - 1) * (p - 1)
      = sigma 1 (p ^ e) * (p - 1) * (a - 1) := by ring
    _ < p ^ e * p * (a - 1) := Nat.mul_lt_mul_of_pos_right h2 ha1
    _ = p ^ e * (p * (a - 1)) := by ring
    _ ≤ p ^ e * ((p - 1) * a) := Nat.mul_le_mul_left _ h3
    _ = p ^ e * a * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma sigma_ge_self {m : ℕ} (hm : 0 < m) : m ≤ sigma 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩)

private lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

private def listProd (qs : List (ℕ × ℕ)) : ℕ :=
  (qs.map fun pe => pe.1 ^ pe.2).prod

private def listSigma (qs : List (ℕ × ℕ)) : ℕ :=
  (qs.map fun pe => sigma 1 (pe.1 ^ pe.2)).prod

private lemma listProd_cons (p e : ℕ) (qs : List (ℕ × ℕ)) :
    listProd ((p, e) :: qs) = p ^ e * listProd qs := by
  simp [listProd]

private lemma listSigma_cons (p e : ℕ) (qs : List (ℕ × ℕ)) :
    listSigma ((p, e) :: qs) = sigma 1 (p ^ e) * listSigma qs := by
  simp [listSigma]

private lemma listProd_append (xs ys : List (ℕ × ℕ)) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  simp [listProd]

private lemma listSigma_append (xs ys : List (ℕ × ℕ)) :
    listSigma (xs ++ ys) = listSigma xs * listSigma ys := by
  simp [listSigma]

private lemma listProd_pos {qs : List (ℕ × ℕ)} (h : ∀ pe ∈ qs, pe.1.Prime) :
    0 < listProd qs := by
  induction qs with
  | nil => simp [listProd]
  | cons pe qs ih =>
    rw [listProd_cons]
    exact Nat.mul_pos (pow_pos (h pe (by simp)).pos _) (ih fun x hx => h x (by simp [hx]))

private lemma listProd_le_listSigma {qs : List (ℕ × ℕ)} (h : ∀ pe ∈ qs, pe.1.Prime) :
    listProd qs ≤ listSigma qs := by
  induction qs with
  | nil => simp [listProd, listSigma]
  | cons pe qs ih =>
    rw [listProd_cons, listSigma_cons]
    exact Nat.mul_le_mul (sigma_ge_self (pow_pos (h pe (by simp)).pos _))
      (ih fun x hx => h x (by simp [hx]))

private lemma listProd_ge_sq_of_last {qs : List (ℕ × ℕ)} {b : ℕ}
    (hqs : ∀ pe ∈ qs, pe.1.Prime ∧ 1 ≤ pe.2)
    (hlast : ∀ q eq, qs.getLast? = some (q, eq) → 2 ≤ eq ∧ b ≤ q)
    (hne : qs ≠ []) :
    b * b ≤ listProd qs := by
  induction qs with
  | nil => exact absurd rfl hne
  | cons pe rest ih =>
    rcases pe with ⟨q, eq⟩
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
      have ⟨heq2, hbq⟩ := hlast q eq ⟨rfl, rfl⟩
      rw [listProd_cons]
      simp only [listProd, List.map_nil, List.prod_nil, mul_one]
      calc b * b ≤ q * q := Nat.mul_le_mul hbq hbq
        _ = q ^ 2 := by ring
        _ ≤ q ^ eq := Nat.pow_le_pow_right (hqs (q, eq) (by simp)).1.pos heq2
    | cons pe2 rest2 =>
      rw [listProd_cons]
      have hsub : b * b ≤ listProd (pe2 :: rest2) :=
        ih (fun x hx => hqs x (by simp [hx]))
          (fun q' eq' hgl => hlast q' eq' (by simpa using hgl)) (by simp)
      have h1 : 1 ≤ q ^ eq := Nat.one_le_pow _ _ (hqs (q, eq) (by simp)).1.pos
      calc b * b = 1 * (b * b) := (one_mul _).symm
        _ ≤ q ^ eq * listProd (pe2 :: rest2) := Nat.mul_le_mul h1 hsub

private lemma listProd_ge_cube {a : ℕ} {cs : List (ℕ × ℕ)} {q eq : ℕ}
    (hcs : cs ≠ [])
    (hqs : ∀ pe ∈ cs ++ [(q, eq)], pe.1.Prime ∧ 1 ≤ pe.2)
    (hpw : ((cs ++ [(q, eq)]).map Prod.fst).Pairwise (· < ·))
    (heq : 2 ≤ eq) (ha : ∀ pe ∈ cs, a ≤ pe.1) :
    a * a * a ≤ listProd (cs ++ [(q, eq)]) := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons pe cs' =>
    rcases pe with ⟨p1, e1⟩
    rw [List.cons_append, listProd_cons]
    have ha1 : a ≤ p1 := ha (p1, e1) (by simp)
    have hp1 : p1.Prime ∧ 1 ≤ e1 := hqs (p1, e1) (by simp)
    have hp1_le : a ≤ p1 ^ e1 := le_trans ha1 (Nat.le_self_pow (by omega) p1)
    have hq_mem : q ∈ ((cs' ++ [(q, eq)]).map Prod.fst) := by simp
    rw [List.cons_append, List.map_cons, List.pairwise_cons] at hpw
    have hp1_lt_q : p1 < q := hpw.1 q hq_mem
    have hrest : a * a ≤ listProd (cs' ++ [(q, eq)]) := by
      apply listProd_ge_sq_of_last (fun x hx => hqs x (by simp [hx]))
      · intro q' eq' hgl
        rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
          Option.some.injEq, Prod.mk.injEq] at hgl
        rcases hgl with ⟨rfl, rfl⟩
        exact ⟨heq, by omega⟩
      · simp
    calc a * a * a = a * (a * a) := by ring
      _ ≤ p1 ^ e1 * listProd (cs' ++ [(q, eq)]) := Nat.mul_le_mul hp1_le hrest

/- Section 4: Soundness of `tailStatus`, `checkPowQ`, `checkLeaf`, `checkPowers`, `goDfs` -/

/-- Generalized invariant for `tailStatusAux`: we have already matched `m` prefix primes
`p_0 < ... < p_{m-1}` against `qs` (or have `qs` entirely consumed when `qs.length ≤ m`). -/
private lemma tailStatusAux_spec {c sc om : ℕ}
    {ps : List ℕ} (hps : ValidPrimeTail ps)
    {qs : List (ℕ × ℕ)}
    (hqs_pr : ∀ pe ∈ qs, pe.1.Prime ∧ 1 ≤ pe.2)
    (hqs_pw : (qs.map Prod.fst).Pairwise (· < ·))
    (hqs_last : ∀ q eq, qs.getLast? = some (q, eq) → 2 ≤ eq)
    (hhead : ∀ p rest, ps = p :: rest → ∀ pe, qs.head? = some pe → p ≤ pe.1)
    {prod num den m : ℕ}
    (hprod_le : prod * listProd qs ≤ UMAX20)
    (hden_pos : 0 < den)
    (hratio : 4 * c * (listProd qs * den) < 3 * sc * (listSigma qs * num))
    (hom : 5 ≤ om + (m + qs.length))
    (h_m_or_qs : 1 ≤ m + qs.length) :
    let st := tailStatusAux c sc om ps prod num den m
    st ≠ 0 ∧ (2 ≤ m + qs.length → st = 2) := by
  induction ps generalizing qs prod num den m with
  | nil =>
    simp [tailStatusAux]
  | cons p rest ih =>
    unfold tailStatusAux
    have hp5 : 5 ≤ p := validPrimeTail_ge5 hps
    split
    · next hcut =>
      have hcut' : UMAX20 < prod * p * p := by simpa [Nat.blt_eq] using hcut
      -- Prove qs must be empty!
      have hqs_nil : qs = [] := by
        by_contra hne
        cases hq : qs with
        | nil => exact hne hq
        | cons pe qs' =>
          have hp_le_pe : p ≤ pe.1 := hhead p rest rfl pe (by simp [hq])
          have hsq : p * p ≤ listProd (pe :: qs') := by
            apply listProd_ge_sq_of_last (by simpa [hq] using hqs_pr)
            · intro q' eq' hgl
              refine ⟨hqs_last q' eq' (by simpa [hq] using hgl), ?_⟩
              have hq'_mem : q' ∈ ((pe :: qs').map Prod.fst) := by
                have := List.mem_of_getLast? hgl
                exact List.mem_map.mpr ⟨(q', eq'), this, rfl⟩
              rw [hq, List.map_cons, List.pairwise_cons] at hqs_pw
              rcases List.mem_cons.mp hq'_mem with rfl | hmem'
              · exact hp_le_pe
              · exact le_trans hp_le_pe (le_of_lt (hqs_pw.1 q' hmem'))
            · simp
          rw [hq] at hprod_le
          have : prod * p * p ≤ prod * listProd (pe :: qs') := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left prod hsq
          omega
      subst hqs_nil
      simp only [List.length_nil, add_zero, listProd, listSigma, List.map_nil, List.prod_nil,
        one_mul] at hom h_m_or_qs hratio
      have hcond1 : Nat.ble 5 (om + m) = true := Nat.ble_eq.mpr hom
      have hcond2 : Nat.blt (4 * c * den) (3 * sc * num) = true := Nat.blt_eq.mpr hratio
      simp only [hcond1, hcond2, Bool.and_self, ↓reduceIte]
      by_cases hm2 : 2 ≤ m
      · have h2 : Nat.ble 2 m = true := Nat.ble_eq.mpr hm2
        simp [h2]
      · have h2 : Nat.ble 2 m = false := by
          cases h : Nat.ble 2 m
          · rfl
          · exact absurd (Nat.ble_eq.mp h) hm2
        have h1 : Nat.ble 1 m = true := Nat.ble_eq.mpr h_m_or_qs
        simp only [h2, h1, ↓reduceIte]
        exact ⟨by decide, fun h => absurd h hm2⟩
    · next hnotcut =>
      have hrest_v : ValidPrimeTail rest := validPrimeTail_tail hps
      cases qs with
      | nil =>
        -- Still no remaining primes in qs; multiply num by p and den by p - 1 (preserves ratio!)
        have hratio' : 4 * c * (listProd [] * (den * (p - 1))) <
            3 * sc * (listSigma [] * (num * p)) := by
          simp only [listProd, listSigma, List.map_nil, List.prod_nil, one_mul] at hratio ⊢
          have h1 : 4 * c * den * (p - 1) < 3 * sc * num * (p - 1) :=
            Nat.mul_lt_mul_of_pos_right hratio (by omega)
          have h2 : 3 * sc * num * (p - 1) ≤ 3 * sc * num * p :=
            Nat.mul_le_mul_left _ (by omega)
          calc 4 * c * (den * (p - 1)) = 4 * c * den * (p - 1) := by ring
            _ < 3 * sc * num * p := lt_of_lt_of_le h1 h2
            _ = 3 * sc * (num * p) := by ring
        have hprod' : prod * p * listProd [] ≤ UMAX20 := by
          have hle : prod * p * p ≤ UMAX20 := by
            simp [Nat.blt_eq] at hnotcut; omega
          simp only [listProd, List.map_nil, List.prod_nil, mul_one]
          have : prod * p ≤ prod * p * p := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have hih := ih hrest_v (qs := []) (m := m + 1) (by simp) (by simp) (by simp)
          (by intro _ _ _ _ h; simp at h) hprod' (Nat.mul_pos hden_pos (by omega))
          hratio' (by simp at hom ⊢; omega) (by omega)
        simp only [List.length_nil, add_zero] at hih ⊢
        exact ⟨hih.1, fun hm2 => hih.2 (by omega)⟩
      | cons pe qs' =>
        rcases pe with ⟨q0, e0⟩
        have hq0_pr : q0.Prime ∧ 1 ≤ e0 := hqs_pr (q0, e0) (by simp)
        have hp_le_q0 : p ≤ q0 := hhead p rest rfl (q0, e0) (by simp)
        have hp_le_pow : p ≤ q0 ^ e0 := le_trans hp_le_q0 (Nat.le_self_pow (by omega) q0)
        have hprod' : prod * p * listProd qs' ≤ UMAX20 := by
          rw [listProd_cons] at hprod_le
          calc prod * p * listProd qs' = prod * (p * listProd qs') := by ring
            _ ≤ prod * (q0 ^ e0 * listProd qs') :=
              Nat.mul_le_mul_left prod (Nat.mul_le_mul_right _ hp_le_pow)
            _ ≤ UMAX20 := hprod_le
        have hsig_step : sigma 1 (q0 ^ e0) * (p - 1) < q0 ^ e0 * p :=
          sigma_prime_pow_mul_pred_lt hq0_pr.1 (by omega) hp_le_q0
        have hratio' : 4 * c * (listProd qs' * (den * (p - 1))) <
            3 * sc * (listSigma qs' * (num * p)) := by
          rw [listProd_cons, listSigma_cons] at hratio
          have hq0_pos : 0 < q0 ^ e0 := pow_pos hq0_pr.1.pos _
          have hmul : 4 * c * (listProd qs' * (den * (p - 1))) * (q0 ^ e0) <
              3 * sc * (listSigma qs' * (num * p)) * (q0 ^ e0) := by
            have h1 : 4 * c * (q0 ^ e0 * listProd qs' * den) * (p - 1) <
                3 * sc * (sigma 1 (q0 ^ e0) * listSigma qs' * num) * (p - 1) :=
              Nat.mul_lt_mul_of_pos_right hratio (by omega)
            have h2 : 3 * sc * (sigma 1 (q0 ^ e0) * listSigma qs' * num) * (p - 1) ≤
                3 * sc * (listSigma qs' * (num * p)) * (q0 ^ e0) := by
              have hle := Nat.le_of_lt hsig_step
              calc 3 * sc * (sigma 1 (q0 ^ e0) * listSigma qs' * num) * (p - 1)
                  = 3 * sc * listSigma qs' * num * (sigma 1 (q0 ^ e0) * (p - 1)) := by ring
                _ ≤ 3 * sc * listSigma qs' * num * (q0 ^ e0 * p) :=
                    Nat.mul_le_mul_left _ hle
                _ = 3 * sc * (listSigma qs' * (num * p)) * q0 ^ e0 := by ring
            calc 4 * c * (listProd qs' * (den * (p - 1))) * q0 ^ e0
                = 4 * c * (q0 ^ e0 * listProd qs' * den) * (p - 1) := by ring
              _ < 3 * sc * (listSigma qs' * (num * p)) * q0 ^ e0 := lt_of_lt_of_le h1 h2
          exact Nat.lt_of_mul_lt_mul_right hmul
        have hhead' : ∀ p' rest', rest = p' :: rest' → ∀ pe', qs'.head? = some pe' → p' ≤ pe'.1 := by
          intro p' rest' hrest_eq pe' hpe'
          subst hrest_eq
          have hpe'_mem : pe' ∈ qs' := List.mem_of_head? hpe'
          have hpe'_pr : pe'.1.Prime := (hqs_pr pe' (by simp [hpe'_mem])).1
          rw [List.map_cons, List.pairwise_cons] at hqs_pw
          have hq0_lt : q0 < pe'.1 := hqs_pw.1 pe'.1 (List.mem_map.mpr ⟨pe', hpe'_mem, rfl⟩)
          exact validPrimeTail_step hps hpe'_pr (lt_of_le_of_lt hp_le_q0 hq0_lt)
        have hlast' : ∀ q eq, qs'.getLast? = some (q, eq) → 2 ≤ eq := by
          intro q eq hgl
          cases hqs'_eq : qs' with
          | nil => simp [hqs'_eq] at hgl
          | cons _ _ =>
            rw [hqs'_eq] at hgl
            exact hqs_last q eq (by simpa [hqs'_eq] using hgl)
        have hlen_eq : m + 1 + qs'.length = m + ((q0, e0) :: qs').length := by
          simp only [List.length_cons]; omega
        have := ih hrest_v (qs := qs')
          (fun x hx => hqs_pr x (by simp [hx]))
          (by rw [List.map_cons, List.pairwise_cons] at hqs_pw; exact hqs_pw.2)
          hlast' hhead' hprod' (Nat.mul_pos hden_pos (by omega))
          hratio' (by rw [hlen_eq]; exact hom) (by rw [hlen_eq]; exact h_m_or_qs)
        simpa [hlen_eq] using this

private lemma tailStatus_sound {c sc om : ℕ}
    {ps : List ℕ} (hps : ValidPrimeTail ps)
    {qs : List (ℕ × ℕ)} (hqs_ne : qs ≠ [])
    (hqs_pr : ∀ pe ∈ qs, pe.1.Prime ∧ 1 ≤ pe.2)
    (hqs_pw : (qs.map Prod.fst).Pairwise (· < ·))
    (hqs_last : ∀ q eq, qs.getLast? = some (q, eq) → 2 ≤ eq)
    (hhead : ∀ p rest, ps = p :: rest → ∀ pe, qs.head? = some pe → p ≤ pe.1)
    (hbound : c * listProd qs ≤ UMAX20)
    (hab : 4 * (c * listProd qs) < 3 * (sc * listSigma qs))
    (hom : 5 ≤ om + qs.length) :
    tailStatus ps c sc om ≠ 0 ∧ (2 ≤ qs.length → tailStatus ps c sc om = 2) := by
  have h1 : 1 ≤ 0 + qs.length := by
    cases qs with
    | nil => exact absurd rfl hqs_ne
    | cons _ _ => simp
  have hspec := tailStatusAux_spec (c := c) (sc := sc) (om := om) hps hqs_pr hqs_pw hqs_last hhead
    (prod := c) (num := 1) (den := 1) (m := 0) hbound (by decide)
    (by simpa [mul_assoc] using hab) (by simpa using hom) h1
  simpa [tailStatus] using hspec

private lemma checkPowQ_sound {p3k ulim c sc q fuel t j : ℕ}
    (hq : q.Prime)
    (hcheck : checkPowQ p3k ulim c sc q fuel (q ^ t) (sigma 1 (q ^ t)) = true)
    (hj_ge : t ≤ j) (hj_lt : j < t + fuel)
    (hu_le : c * q ^ j ≤ ulim)
    (h4u : 4 * (c * q ^ j) < 3 * (sc * sigma 1 (q ^ j)))
    (hA_lo : sc * sigma 1 (q ^ j) < p3k * (3 * (sc * sigma 1 (q ^ j)) - 4 * (c * q ^ j)))
    (hA_hi : p3k * (3 * (sc * sigma 1 (q ^ j)) - 4 * (c * q ^ j)) < 3 * (sc * sigma 1 (q ^ j))) :
    False := by
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    unfold checkPowQ at hcheck
    split at hcheck
    · next hbig =>
      have hbig' : ulim < c * q ^ t := by simpa [Nat.blt_eq] using hbig
      have hle : c * q ^ t ≤ c * q ^ j :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_right hq.pos hj_ge)
      omega
    · next hnotbig =>
      by_cases heq : j = t
      · subst heq
        have h4u_b : Nat.blt (4 * (c * q ^ j)) (3 * (sc * sigma 1 (q ^ j))) = true :=
          Nat.blt_eq.mpr h4u
        have hlo_b : Nat.blt (sc * sigma 1 (q ^ j))
            (p3k * (3 * (sc * sigma 1 (q ^ j)) - 4 * (c * q ^ j))) = true :=
          Nat.blt_eq.mpr hA_lo
        have hhi_b : Nat.blt (p3k * (3 * (sc * sigma 1 (q ^ j)) - 4 * (c * q ^ j)))
            (3 * (sc * sigma 1 (q ^ j))) = true :=
          Nat.blt_eq.mpr hA_hi
        simp [h4u_b, hlo_b, hhi_b] at hcheck
      · dsimp only at hcheck
        cases hok_val : (if Nat.blt (4 * (c * q ^ t)) (3 * (sc * sigma 1 (q ^ t))) then
            !(Nat.blt (sc * sigma 1 (q ^ t))
              (p3k * (3 * (sc * sigma 1 (q ^ t)) - 4 * (c * q ^ t))) &&
              Nat.blt (p3k * (3 * (sc * sigma 1 (q ^ t)) - 4 * (c * q ^ t)))
              (3 * (sc * sigma 1 (q ^ t))))
            else true)
        · rw [hok_val] at hcheck
          simp at hcheck
        · simp only [hok_val, ↓reduceIte] at hcheck
          have hpow : q ^ t * q = q ^ (t + 1) := (pow_succ q t).symm
          have hsig : sigma 1 (q ^ t) * q + 1 = sigma 1 (q ^ (t + 1)) :=
            (sigma_prime_pow_succ hq t).symm
          rw [hpow, hsig] at hcheck
          exact ih hcheck (by omega) (by omega)

private lemma sigma_prime_sq {q : ℕ} (hq : q.Prime) :
    sigma 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

private lemma checkLeafK_sound {p3k ulim c sc qmin delta q j : ℕ}
    (hq : q.Prime) (hqmin : 5 ≤ qmin) (hq_ge : qmin ≤ q)
    (hq_eq : q = (4 * p3k * c) / (p3k * delta + sc))
    (hc_pos : 0 < c)
    (hcheck : checkLeafK p3k ulim c sc qmin delta = true)
    (hu_le : c * q ^ (j + 2) ≤ ulim) (hulim_le : ulim ≤ UMAX20)
    (h4u : 4 * (c * q ^ (j + 2)) < 3 * (sc * sigma 1 (q ^ (j + 2))))
    (hA_lo : sc * sigma 1 (q ^ (j + 2)) <
      p3k * (3 * (sc * sigma 1 (q ^ (j + 2))) - 4 * (c * q ^ (j + 2))))
    (hA_hi : p3k * (3 * (sc * sigma 1 (q ^ (j + 2))) - 4 * (c * q ^ (j + 2))) <
      3 * (sc * sigma 1 (q ^ (j + 2)))) : False := by
  unfold checkLeafK at hcheck
  have h1 : ¬ ulim < c * qmin * qmin := by
    have : c * qmin * qmin ≤ c * q ^ (j + 2) := by
      calc c * qmin * qmin = c * (qmin * qmin) := by ring
        _ ≤ c * (q * q) := Nat.mul_le_mul_left c (Nat.mul_le_mul hq_ge hq_ge)
        _ = c * q ^ 2 := by ring
        _ ≤ c * q ^ (j + 2) := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hq.pos (by omega))
    omega
  have h1b : Nat.blt ulim (c * qmin * qmin) = false := by
    cases h : Nat.blt ulim (c * qmin * qmin)
    · rfl
    · exact absurd (Nat.blt_eq.mp h) h1
  rw [h1b] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  rw [← hq_eq] at hcheck
  have h2b : Nat.blt q qmin = false := by
    cases h : Nat.blt q qmin
    · rfl
    · exact absurd (Nat.blt_eq.mp h) (by omega)
  rw [h2b] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hqsq : q * q = q ^ 2 := by ring
  rw [hqsq, ← sigma_prime_sq hq] at hcheck
  have hj_lt : j + 2 < 2 + 20 := by
    by_contra hbig
    have hge22 : 22 ≤ j + 2 := by omega
    have h522 : UMAX20 < 5 ^ 22 := by decide
    have hq22 : 5 ^ 22 ≤ q ^ (j + 2) :=
      le_trans (Nat.pow_le_pow_left (by omega) 22) (Nat.pow_le_pow_right hq.pos hge22)
    have : UMAX20 < c * q ^ (j + 2) := by
      calc UMAX20 < 5 ^ 22 := h522
        _ = 1 * 5 ^ 22 := (one_mul _).symm
        _ ≤ c * q ^ (j + 2) := Nat.mul_le_mul hc_pos hq22
    omega
  exact checkPowQ_sound hq hcheck (by omega) hj_lt hu_le h4u hA_lo hA_hi

private lemma checkLeaf_sound {k qmin c sc q j : ℕ}
    (hk : k = 20 ∨ k = 21 ∨ k = 22)
    (hq : q.Prime) (hqmin : 5 ≤ qmin) (hq_ge : qmin ≤ q)
    (hc_pos : 0 < c) (h3sc : 3 * sc < 4 * c)
    (hq_eq : q = (4 * 3 ^ k * c) / (3 ^ k * (4 * c - 3 * sc) + sc))
    (hn_lt : 3 ^ k * (c * q ^ (j + 2)) < 10 ^ 21)
    (h4u : 4 * (c * q ^ (j + 2)) < 3 * (sc * sigma 1 (q ^ (j + 2))))
    (hA_lo : sc * sigma 1 (q ^ (j + 2)) <
      3 ^ k * (3 * (sc * sigma 1 (q ^ (j + 2))) - 4 * (c * q ^ (j + 2))))
    (hA_hi : 3 ^ k * (3 * (sc * sigma 1 (q ^ (j + 2))) - 4 * (c * q ^ (j + 2))) <
      3 * (sc * sigma 1 (q ^ (j + 2))))
    (hcheck : checkLeaf qmin c sc = true) : False := by
  have hu20 : c * q ^ (j + 2) ≤ UMAX20 := by
    have hk20 : 20 ≤ k := by rcases hk with rfl | rfl | rfl <;> omega
    have h3 : P3_20 ≤ 3 ^ k := by
      change 3 ^ 20 ≤ 3 ^ k
      exact Nat.pow_le_pow_right (by decide) hk20
    have hmul : P3_20 * (c * q ^ (j + 2)) < 10 ^ 21 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ h3) hn_lt
    unfold P3_20 at hmul
    unfold UMAX20
    omega
  unfold checkLeaf at hcheck
  have h1 : ¬ UMAX20 < c * qmin * qmin := by
    have : c * qmin * qmin ≤ c * q ^ (j + 2) := by
      calc c * qmin * qmin = c * (qmin * qmin) := by ring
        _ ≤ c * (q * q) := Nat.mul_le_mul_left c (Nat.mul_le_mul hq_ge hq_ge)
        _ = c * q ^ 2 := by ring
        _ ≤ c * q ^ (j + 2) := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hq.pos (by omega))
    omega
  have h1b : Nat.blt UMAX20 (c * qmin * qmin) = false := by
    cases h : Nat.blt UMAX20 (c * qmin * qmin)
    · rfl
    · exact absurd (Nat.blt_eq.mp h) h1
  rw [h1b] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have h2 : ¬ 3 * sc * qmin ≤ 4 * c * (qmin - 1) := by
    have hsig := sigma_prime_pow_mul_pred_lt (e := j + 2) hq (by omega) hq_ge
    have hmul : 4 * c * (qmin - 1) * q ^ (j + 2) < 3 * sc * qmin * q ^ (j + 2) := calc
      4 * c * (qmin - 1) * q ^ (j + 2)
        = 4 * (c * q ^ (j + 2)) * (qmin - 1) := by ring
      _ < 3 * (sc * sigma 1 (q ^ (j + 2))) * (qmin - 1) :=
          Nat.mul_lt_mul_of_pos_right h4u (by omega)
      _ = 3 * sc * (sigma 1 (q ^ (j + 2)) * (qmin - 1)) := by ring
      _ ≤ 3 * sc * (q ^ (j + 2) * qmin) := Nat.mul_le_mul_left _ (Nat.le_of_lt hsig)
      _ = 3 * sc * qmin * q ^ (j + 2) := by ring
    have := Nat.lt_of_mul_lt_mul_right hmul
    omega
  have h2b : Nat.ble (3 * sc * qmin) (4 * c * (qmin - 1)) = false := by
    cases h : Nat.ble (3 * sc * qmin) (4 * c * (qmin - 1))
    · rfl
    · exact absurd (Nat.ble_eq.mp h) h2
  rw [h2b] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  set delta := 4 * c - 3 * sc
  have hdelta_pos : 0 < delta := by omega
  have h3 : ¬ (4 * c) / delta < qmin := by
    have hq_le : q ≤ (4 * c) / delta := by
      rw [hq_eq]
      have hdiv1 : (4 * 3 ^ k * c) / (3 ^ k * delta + sc) ≤ (4 * 3 ^ k * c) / (3 ^ k * delta) :=
        Nat.div_le_div_left (Nat.le_add_right _ _) (Nat.mul_pos (pow_pos (by decide) k) hdelta_pos)
      have hdiv2 : (4 * 3 ^ k * c) / (3 ^ k * delta) = (4 * c) / delta := by
        rw [show 4 * 3 ^ k * c = 3 ^ k * (4 * c) by ring]
        exact Nat.mul_div_mul_left (4 * c) delta (pow_pos (by decide) k)
      omega
    omega
  have h3b : Nat.blt ((4 * c) / delta) qmin = false := by
    cases h : Nat.blt ((4 * c) / delta) qmin
    · rfl
    · exact absurd (Nat.blt_eq.mp h) h3
  rw [h3b] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hk20_ok : checkLeafK P3_20 UMAX20 c sc qmin delta = true := by
    split at hcheck <;> [assumption; contradiction]
  simp only [hk20_ok, ↓reduceIte] at hcheck
  have hk21_ok : checkLeafK P3_21 UMAX21 c sc qmin delta = true := by
    split at hcheck <;> [assumption; contradiction]
  simp only [hk21_ok, ↓reduceIte] at hcheck
  have hk22_ok : checkLeafK P3_22 UMAX22 c sc qmin delta = true := hcheck
  rcases hk with rfl | rfl | rfl
  · have hp3 : 3 ^ 20 = P3_20 := by decide
    rw [hp3] at hq_eq hn_lt hA_lo hA_hi
    exact checkLeafK_sound hq hqmin hq_ge hq_eq hc_pos hk20_ok hu20 le_rfl h4u hA_lo hA_hi
  · have hp3 : 3 ^ 21 = P3_21 := by decide
    rw [hp3] at hq_eq hn_lt hA_lo hA_hi
    have hu21 : c * q ^ (j + 2) ≤ UMAX21 := by unfold P3_21 at hn_lt; unfold UMAX21; omega
    exact checkLeafK_sound hq hqmin hq_ge hq_eq hc_pos hk21_ok hu21 (by decide) h4u hA_lo hA_hi
  · have hp3 : 3 ^ 22 = P3_22 := by decide
    rw [hp3] at hq_eq hn_lt hA_lo hA_hi
    have hu22 : c * q ^ (j + 2) ≤ UMAX22 := by unfold P3_22 at hn_lt; unfold UMAX22; omega
    exact checkLeafK_sound hq hqmin hq_ge hq_eq hc_pos hk22_ok hu22 (by decide) h4u hA_lo hA_hi

private lemma checkPowers_sound {p c sc fuel t e : ℕ} {cont : ℕ → ℕ → Bool}
    (hp : p.Prime)
    (hcheck : checkPowers p c sc cont fuel (p ^ t) (sigma 1 (p ^ t)) = true)
    (he_ge : t ≤ e) (he_lt : e < t + fuel)
    (hbound : c * p ^ e * p * p ≤ UMAX20)
    (hratio : 3 * (sc * sigma 1 (p ^ e)) < 4 * (c * p ^ e)) :
    cont (c * p ^ e) (sc * sigma 1 (p ^ e)) = true := by
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    unfold checkPowers at hcheck
    dsimp only at hcheck
    have hnotbig : ¬ UMAX20 < c * p ^ t * p * p := by
      have : c * p ^ t * p * p ≤ c * p ^ e * p * p := by
        have hpe := Nat.pow_le_pow_right hp.pos he_ge
        calc c * p ^ t * p * p = c * p ^ t * (p * p) := by ring
          _ ≤ c * p ^ e * (p * p) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c hpe)
          _ = c * p ^ e * p * p := by ring
      omega
    have hnotbig_b : Nat.blt UMAX20 (c * p ^ t * p * p) = false := by
      cases h : Nat.blt UMAX20 (c * p ^ t * p * p)
      · rfl
      · exact absurd (Nat.blt_eq.mp h) hnotbig
    rw [hnotbig_b] at hcheck
    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
    -- Also 3 * (sc * sigma 1 (p^t)) < 4 * (c * p^t) because sigma(p^t)/p^t <= sigma(p^e)/p^e!
    have hratio_t : 3 * (sc * sigma 1 (p ^ t)) < 4 * (c * p ^ t) := by
      have hmono : sigma 1 (p ^ t) * p ^ e ≤ sigma 1 (p ^ e) * p ^ t := by
        -- Induction on e - t
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he_ge
        clear he_ge he_lt hbound hratio hnotbig hnotbig_b hcheck ih
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [← Nat.add_assoc, sigma_prime_pow_succ hp, pow_succ]
          calc sigma 1 (p ^ t) * (p ^ (t + d) * p)
              = sigma 1 (p ^ t) * p ^ (t + d) * p := by ring
            _ ≤ sigma 1 (p ^ (t + d)) * p ^ t * p := Nat.mul_le_mul_right p ihd
            _ ≤ (sigma 1 (p ^ (t + d)) * p + 1) * p ^ t := by
                rw [add_mul, one_mul]
                have : sigma 1 (p ^ (t + d)) * p ^ t * p = sigma 1 (p ^ (t + d)) * p * p ^ t := by ring
                omega
      have hmul : 3 * (sc * sigma 1 (p ^ t)) * p ^ e < 4 * (c * p ^ t) * p ^ e := calc
        3 * (sc * sigma 1 (p ^ t)) * p ^ e
          = 3 * sc * (sigma 1 (p ^ t) * p ^ e) := by ring
        _ ≤ 3 * sc * (sigma 1 (p ^ e) * p ^ t) := Nat.mul_le_mul_left _ hmono
        _ = 3 * (sc * sigma 1 (p ^ e)) * p ^ t := by ring
        _ < 4 * (c * p ^ e) * p ^ t := Nat.mul_lt_mul_of_pos_right hratio (pow_pos hp.pos _)
        _ = 4 * (c * p ^ t) * p ^ e := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hratio_b : Nat.ble (4 * (c * p ^ t)) (3 * (sc * sigma 1 (p ^ t))) = false := by
      cases h : Nat.ble (4 * (c * p ^ t)) (3 * (sc * sigma 1 (p ^ t)))
      · rfl
      · exact absurd (Nat.ble_eq.mp h) (by omega)
    rw [hratio_b] at hcheck
    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
    have hcont_t : cont (c * p ^ t) (sc * sigma 1 (p ^ t)) = true := by
      split at hcheck <;> [assumption; contradiction]
    by_cases heq : e = t
    · subst heq; exact hcont_t
    · simp only [hcont_t, ↓reduceIte] at hcheck
      have hpow : p ^ t * p = p ^ (t + 1) := (pow_succ p t).symm
      have hsig : sigma 1 (p ^ t) * p + 1 = sigma 1 (p ^ (t + 1)) :=
        (sigma_prime_pow_succ hp t).symm
      rw [hpow, hsig] at hcheck
      exact ih hcheck (by omega) (by omega)

private lemma goDfs_sound {ps : List ℕ} (hps : ValidPrimeTail ps)
    {c sc om k q j : ℕ} {cs : List (ℕ × ℕ)} {first : Bool}
    (hcheck : goDfs ps c sc om first = true)
    (hc_pos : 0 < c)
    (hk : k = 20 ∨ k = 21 ∨ k = 22)
    (hq : q.Prime)
    (hqs_pr : ∀ pe ∈ cs ++ [(q, j + 2)], pe.1.Prime ∧ 1 ≤ pe.2)
    (hqs_pw : ((cs ++ [(q, j + 2)]).map Prod.fst).Pairwise (· < ·))
    (hom : 5 ≤ om + (cs ++ [(q, j + 2)]).length)
    (hhead : ∀ p rest, ps = p :: rest → ∀ pe, (cs ++ [(q, j + 2)]).head? = some pe → p ≤ pe.1)
    (hfirst : first = false → cs ≠ [])
    (hc_full_ab : 3 * (sc * listSigma cs) < 4 * (c * listProd cs))
    (hq_eq : q = (4 * 3 ^ k * (c * listProd cs)) /
      (3 ^ k * (4 * (c * listProd cs) - 3 * (sc * listSigma cs)) + sc * listSigma cs))
    (hn_lt : 3 ^ k * (c * listProd (cs ++ [(q, j + 2)])) < 10 ^ 21)
    (h4u : 4 * (c * listProd (cs ++ [(q, j + 2)])) < 3 * (sc * listSigma (cs ++ [(q, j + 2)])))
    (hA_lo : sc * listSigma (cs ++ [(q, j + 2)]) <
      3 ^ k * (3 * (sc * listSigma (cs ++ [(q, j + 2)])) -
        4 * (c * listProd (cs ++ [(q, j + 2)]))))
    (hA_hi : 3 ^ k * (3 * (sc * listSigma (cs ++ [(q, j + 2)])) -
        4 * (c * listProd (cs ++ [(q, j + 2)]))) <
      3 * (sc * listSigma (cs ++ [(q, j + 2)]))) : False := by
  induction ps generalizing c sc om cs first with
  | nil => simp [goDfs] at hcheck
  | cons p rest ih =>
    have hp5 : 5 ≤ p := validPrimeTail_ge5 hps
    have hrest_v : ValidPrimeTail rest := validPrimeTail_tail hps
    have hu20 : c * listProd (cs ++ [(q, j + 2)]) ≤ UMAX20 := by
      have hk20 : 20 ≤ k := by rcases hk with rfl | rfl | rfl <;> omega
      have h3 : P3_20 ≤ 3 ^ k := by
        change 3 ^ 20 ≤ 3 ^ k
        exact Nat.pow_le_pow_right (by decide) hk20
      have hmul : P3_20 * (c * listProd (cs ++ [(q, j + 2)])) < 10 ^ 21 :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ h3) hn_lt
      unfold P3_20 at hmul
      unfold UMAX20
      omega
    have hlast : ∀ q' eq', (cs ++ [(q, j + 2)]).getLast? = some (q', eq') → 2 ≤ eq' := by
      intro q' eq' hgl
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
        Option.some.injEq, Prod.mk.injEq] at hgl
      omega
    have hts := tailStatus_sound hps (by simp) hqs_pr hqs_pw hlast hhead hu20 h4u hom
    -- Helper: once we know cs ≠ [], both checkPowers and goDfs rest hold!
    have hstep : cs ≠ [] →
        checkPowers p c sc (fun c2 sc2 => goDfs rest c2 sc2 (om + 1) true) 20 p (p + 1) = true →
        goDfs rest c sc om false = true → False := by
      intro hcs_ne hpow_ok hskip_ok
      cases hcs_eq : cs with
      | nil => exact hcs_ne hcs_eq
      | cons pe1 cs' =>
        rcases pe1 with ⟨p1, e1⟩
        have hp_le_p1 : p ≤ p1 := hhead p rest rfl (p1, e1) (by simp [hcs_eq])
        by_cases hpeq : p = p1
        · subst hpeq
          have hp_pr : p.Prime := (hqs_pr (p, e1) (by simp [hcs_eq])).1
          have he1_ge : 1 ≤ e1 := (hqs_pr (p, e1) (by simp [hcs_eq])).2
          have hpw' : ((cs' ++ [(q, j + 2)]).map Prod.fst).Pairwise (· < ·) := by
            rw [hcs_eq, List.cons_append, List.map_cons, List.pairwise_cons] at hqs_pw
            exact hqs_pw.2
          have hpw_hd : ∀ x ∈ ((cs' ++ [(q, j + 2)]).map Prod.fst), p < x := by
            rw [hcs_eq, List.cons_append, List.map_cons, List.pairwise_cons] at hqs_pw
            exact hqs_pw.1
          have hp_lt_q : p < q := hpw_hd q (by simp)
          have hbound_pe : c * p ^ e1 * p * p ≤ UMAX20 := by
            have hsq : p * p ≤ listProd (cs' ++ [(q, j + 2)]) := by
              apply listProd_ge_sq_of_last (fun x hx => hqs_pr x (by simp [hcs_eq, hx]))
              · intro q' eq' hgl
                rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
                  Option.some.injEq, Prod.mk.injEq] at hgl
                rcases hgl with ⟨rfl, rfl⟩
                exact ⟨by omega, by omega⟩
              · simp
            rw [hcs_eq, List.cons_append, listProd_cons] at hu20
            calc c * p ^ e1 * p * p = c * (p ^ e1 * (p * p)) := by ring
              _ ≤ c * (p ^ e1 * listProd (cs' ++ [(q, j + 2)])) :=
                  Nat.mul_le_mul_left c (Nat.mul_le_mul_left _ hsq)
              _ ≤ UMAX20 := hu20
          have he1_lt : e1 < 1 + 20 := by
            by_contra hbig
            have h21 : 21 ≤ e1 := by omega
            have h521 : UMAX20 < 5 ^ 21 := by decide
            have hp21 : 5 ^ 21 ≤ p ^ e1 :=
              le_trans (Nat.pow_le_pow_left hp5 21) (Nat.pow_le_pow_right hp_pr.pos h21)
            have hmul1 : p ^ e1 ≤ c * p ^ e1 * p * p := by
              calc p ^ e1 = 1 * p ^ e1 * 1 * 1 := by ring
                _ ≤ c * p ^ e1 * p * p :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc_pos le_rfl) (by omega)) (by omega)
            omega
          have hratio_pe : 3 * (sc * sigma 1 (p ^ e1)) < 4 * (c * p ^ e1) := by
            rw [hcs_eq, listProd_cons, listSigma_cons] at hc_full_ab
            have hcs'_pr : ∀ pe ∈ cs', pe.1.Prime :=
              fun pe hpe => (hqs_pr pe (by simp [hcs_eq, hpe])).1
            have hcs'_pos : 0 < listProd cs' := listProd_pos hcs'_pr
            have hcs'_le : listProd cs' ≤ listSigma cs' := listProd_le_listSigma hcs'_pr
            have hmul : 3 * (sc * sigma 1 (p ^ e1)) * listProd cs' <
                4 * (c * p ^ e1) * listProd cs' := calc
              3 * (sc * sigma 1 (p ^ e1)) * listProd cs'
                ≤ 3 * (sc * sigma 1 (p ^ e1)) * listSigma cs' :=
                  Nat.mul_le_mul_left _ hcs'_le
              _ = 3 * (sc * (sigma 1 (p ^ e1) * listSigma cs')) := by ring
              _ < 4 * (c * (p ^ e1 * listProd cs')) := hc_full_ab
              _ = 4 * (c * p ^ e1) * listProd cs' := by ring
            exact Nat.lt_of_mul_lt_mul_right hmul
          have hp1_sig : sigma 1 (p ^ 1) = p + 1 := by
            rw [sigma_one_apply_prime_pow hp_pr, Finset.sum_range_succ, Finset.sum_range_one]
            ring
          have hpow_ok' : checkPowers p c sc (fun c2 sc2 => goDfs rest c2 sc2 (om + 1) true)
              20 (p ^ 1) (sigma 1 (p ^ 1)) = true := by
            rw [hp1_sig, pow_one]
            exact hpow_ok
          have hnext_ok := checkPowers_sound hp_pr hpow_ok' he1_ge he1_lt hbound_pe hratio_pe
          have hhead' : ∀ p' rest', rest = p' :: rest' → ∀ pe',
              (cs' ++ [(q, j + 2)]).head? = some pe' → p' ≤ pe'.1 := by
            intro p' rest' hrest_eq pe' hpe'
            subst hrest_eq
            have hpe'_mem : pe' ∈ cs' ++ [(q, j + 2)] := List.mem_of_head? hpe'
            have hpe'_pr : pe'.1.Prime := (hqs_pr pe' (by simp [hcs_eq, hpe'_mem])).1
            have hp_lt_pe' : p < pe'.1 := hpw_hd pe'.1 (List.mem_map.mpr ⟨pe', hpe'_mem, rfl⟩)
            exact validPrimeTail_step hps hpe'_pr hp_lt_pe'
          have hprod_eq : c * listProd (cs ++ [(q, j + 2)]) =
              c * p ^ e1 * listProd (cs' ++ [(q, j + 2)]) := by
            rw [hcs_eq, List.cons_append, listProd_cons]; ring
          have hsig_eq : sc * listSigma (cs ++ [(q, j + 2)]) =
              sc * sigma 1 (p ^ e1) * listSigma (cs' ++ [(q, j + 2)]) := by
            rw [hcs_eq, List.cons_append, listSigma_cons]; ring
          have hc_eq : c * listProd cs = c * p ^ e1 * listProd cs' := by
            rw [hcs_eq, listProd_cons]; ring
          have hsc_eq : sc * listSigma cs = sc * sigma 1 (p ^ e1) * listSigma cs' := by
            rw [hcs_eq, listSigma_cons]; ring
          have hom' : 5 ≤ om + 1 + (cs' ++ [(q, j + 2)]).length := by
            rw [hcs_eq] at hom
            simp only [List.cons_append, List.length_cons] at hom ⊢
            omega
          exact ih hrest_v hnext_ok (Nat.mul_pos hc_pos (pow_pos hp_pr.pos _))
            (fun x hx => hqs_pr x (by simp [hcs_eq, hx])) hpw' hom'
            hhead' (by simp)
            (by rw [← hc_eq, ← hsc_eq]; exact hc_full_ab)
            (by rw [← hc_eq, ← hsc_eq]; exact hq_eq)
            (by rw [← hprod_eq]; exact hn_lt)
            (by rw [← hprod_eq, ← hsig_eq]; exact h4u)
            (by rw [← hprod_eq, ← hsig_eq]; exact hA_lo)
            (by rw [← hprod_eq, ← hsig_eq]; exact hA_hi)
        · -- Subcase p < p1: skip p!
          have hp_lt_p1 : p < p1 := lt_of_le_of_ne hp_le_p1 hpeq
          have hhead' : ∀ p' rest', rest = p' :: rest' → ∀ pe',
              (cs ++ [(q, j + 2)]).head? = some pe' → p' ≤ pe'.1 := by
            intro p' rest' hrest_eq pe' hpe'
            subst hrest_eq
            rw [hcs_eq, List.cons_append, List.head?_cons, Option.some.injEq] at hpe'
            subst hpe'
            exact validPrimeTail_step hps (hqs_pr (p1, e1) (by simp [hcs_eq])).1 hp_lt_p1
          exact ih hrest_v hskip_ok hc_pos hqs_pr hqs_pw hom hhead'
            (fun _ => hcs_ne) hc_full_ab hq_eq hn_lt h4u hA_lo hA_hi
    -- Now split on `first`!
    unfold goDfs at hcheck
    dsimp only at hcheck
    cases first with
    | true =>
      simp only [↓reduceIte] at hcheck
      have hst0 : Nat.beq (tailStatus (p :: rest) c sc om) 0 = false := by
        cases h : Nat.beq (tailStatus (p :: rest) c sc om) 0
        · rfl
        · exact absurd (Nat.beq_eq.mp h) hts.1
      rw [hst0] at hcheck
      simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      by_cases hcs_empty : cs = []
      · subst hcs_empty
        simp only [List.nil_append, List.length_singleton, listProd, listSigma, List.map_nil,
          List.prod_nil, mul_one, List.map_singleton, List.prod_singleton] at hom hhead hc_full_ab hq_eq hn_lt h4u hA_lo hA_hi
        have hom4 : 4 ≤ om := by omega
        have hom4_b : Nat.ble 4 om = true := Nat.ble_eq.mpr hom4
        simp only [hom4_b, ↓reduceIte] at hcheck
        have hleaf_ok : checkLeaf p c sc = true := by
          cases h : checkLeaf p c sc
          · simp [h] at hcheck
          · rfl
        have hp_le_q : p ≤ q := hhead p rest rfl (q, j + 2) rfl
        exact checkLeaf_sound hk hq hp5 hp_le_q hc_pos hc_full_ab hq_eq hn_lt h4u hA_lo hA_hi hleaf_ok
      · have hlen2 : 2 ≤ (cs ++ [(q, j + 2)]).length := by
          cases cs with
          | nil => exact absurd rfl hcs_empty
          | cons _ _ => simp
        have hst2 : tailStatus (p :: rest) c sc om = 2 := hts.2 hlen2
        have hleaf_not_false : (if Nat.ble 4 om then checkLeaf p c sc else true) = true := by
          cases h : (if Nat.ble 4 om then checkLeaf p c sc else true)
          · rw [h] at hcheck; simp at hcheck
          · rfl
        rw [hleaf_not_false] at hcheck
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hst2] at hcheck
        have hcube : c * p * p * p ≤ UMAX20 := by
          have hp_le_all : ∀ pe ∈ cs, p ≤ pe.1 := by
            cases hcs_eq : cs with
            | nil => intro _ h; simp at h
            | cons pe1 cs' =>
              intro pe hpe
              have hp_le1 : p ≤ pe1.1 := hhead p rest rfl pe1 (by simp [hcs_eq])
              rcases List.mem_cons.mp hpe with rfl | hmem'
              · exact hp_le1
              · rw [hcs_eq, List.cons_append, List.map_cons, List.pairwise_cons] at hqs_pw
                have hlt := hqs_pw.1 pe.1 (List.mem_map.mpr ⟨pe, List.mem_append_left _ hmem', rfl⟩)
                omega
          have h3 := listProd_ge_cube hcs_empty hqs_pr hqs_pw (by omega) hp_le_all
          calc c * p * p * p = c * (p * p * p) := by ring
            _ ≤ c * listProd (cs ++ [(q, j + 2)]) := Nat.mul_le_mul_left c h3
            _ ≤ UMAX20 := hu20
        have hcube_b : Nat.blt UMAX20 (c * p * p * p) = false := by
          cases h : Nat.blt UMAX20 (c * p * p * p)
          · rfl
          · exact absurd (Nat.blt_eq.mp h) (by omega)
        have h21_b : Nat.beq 2 1 = false := rfl
        rw [h21_b, hcube_b] at hcheck
        simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
        have hpow_ok : checkPowers p c sc
            (fun c2 sc2 => goDfs rest c2 sc2 (om + 1) true) 20 p (p + 1) = true := by
          split at hcheck <;> [assumption; contradiction]
        simp only [hpow_ok, ↓reduceIte] at hcheck
        exact hstep hcs_empty hpow_ok hcheck
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      have hcs_ne : cs ≠ [] := hfirst rfl
      have hlen2 : 2 ≤ (cs ++ [(q, j + 2)]).length := by
        cases cs with
        | nil => exact absurd rfl hcs_ne
        | cons _ _ => simp
      have hst2 : tailStatus (p :: rest) c sc om = 2 := hts.2 hlen2
      have hcube : c * p * p * p ≤ UMAX20 := by
        have hp_le_all : ∀ pe ∈ cs, p ≤ pe.1 := by
          cases hcs_eq : cs with
          | nil => intro _ h; simp at h
          | cons pe1 cs' =>
            intro pe hpe
            have hp_le1 : p ≤ pe1.1 := hhead p rest rfl pe1 (by simp [hcs_eq])
            rcases List.mem_cons.mp hpe with rfl | hmem'
            · exact hp_le1
            · rw [hcs_eq, List.cons_append, List.map_cons, List.pairwise_cons] at hqs_pw
              have hlt := hqs_pw.1 pe.1 (List.mem_map.mpr ⟨pe, List.mem_append_left _ hmem', rfl⟩)
              omega
        have h3 := listProd_ge_cube hcs_ne hqs_pr hqs_pw (by omega) hp_le_all
        calc c * p * p * p = c * (p * p * p) := by ring
          _ ≤ c * listProd (cs ++ [(q, j + 2)]) := Nat.mul_le_mul_left c h3
          _ ≤ UMAX20 := hu20
      have hcube_b : Nat.blt UMAX20 (c * p * p * p) = false := by
        cases h : Nat.blt UMAX20 (c * p * p * p)
        · rfl
        · exact absurd (Nat.blt_eq.mp h) (by omega)
      rw [hcube_b, hst2] at hcheck
      simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      have h22_b : Nat.beq 2 2 = true := rfl
      rw [h22_b] at hcheck
      simp only [↓reduceIte] at hcheck
      have hpow_ok : checkPowers p c sc
          (fun c2 sc2 => goDfs rest c2 sc2 (om + 1) true) 20 p (p + 1) = true := by
        split at hcheck <;> [assumption; contradiction]
      simp only [hpow_ok, ↓reduceIte] at hcheck
      exact hstep hcs_ne hpow_ok hcheck

/- Section 5: Kernel evaluation of the finite search -/

private theorem goDfs_primesList : goDfs primesList 1 1 0 true = true := by
  decide +kernel

/- Section 6: Reduction from `H4` hypotheses to `goDfs_sound` -/

private lemma sorted_factorization_eq {m : ℕ} (hm : m ≠ 0) :
    let cs := m.primeFactors.sort.map fun p => (p, m.factorization p)
    listProd cs = m ∧ listSigma cs = sigma 1 m := by
  intro cs
  have hnodup : m.primeFactors.sort.Nodup := Finset.sort_nodup _ _
  have hprod : listProd cs = m := by
    dsimp [listProd, cs]
    rw [List.map_map]
    change (m.primeFactors.sort.map (fun p => p ^ m.factorization p)).prod = m
    rw [← List.prod_toFinset _ hnodup, Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hm).symm
  have hsig : listSigma cs = sigma 1 m := by
    dsimp [listSigma, cs]
    rw [List.map_map]
    change (m.primeFactors.sort.map (fun p => sigma 1 (p ^ m.factorization p))).prod = sigma 1 m
    rw [← List.prod_toFinset _ hnodup, Finset.sort_toFinset]
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm]
    symm
    apply sigma_prod_coprime
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  exact ⟨hprod, hsig⟩

private lemma odd_ge5_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hne3 : p ≠ 3) : 5 ≤ p := by
  have h2 := hp.two_le
  obtain ⟨t, ht⟩ := hodd
  omega

private lemma q_ge_17_of_four_primes {c q : ℕ} (hq : q.Prime)
    (hc_card : 4 ≤ c.primeFactors.card)
    (hc_ge5 : ∀ p ∈ c.primeFactors, p.Prime ∧ 5 ≤ p ∧ p < q) : 17 ≤ q := by
  by_contra hlt
  push Not at hlt
  have hq13 : q ≤ 13 := by
    by_contra hq14
    push Not at hq14
    interval_cases q <;> norm_num at hq
  have hsub : c.primeFactors ⊆ ({5, 7, 11} : Finset ℕ) := by
    intro p hp
    obtain ⟨hp_pr, hp5, hpq⟩ := hc_ge5 p hp
    have hp13 : p < 13 := lt_of_lt_of_le hpq hq13
    interval_cases p <;> first | decide | exact absurd hp_pr (by decide)
  have hcard_le := Finset.card_le_card hsub
  have h3 : ({5, 7, 11} : Finset ℕ).card = 3 := by decide
  omega

private theorem main_false {b q j : ℕ} (h20 : 20 ≤ b.factorization 3)
    (hb1 : 1 < b) (hq : q.Prime) (hcop : b.Coprime q)
    (hlargest : ∀ p ∈ b.primeFactors, p < q)
    (hn_lt : b * q ^ (j + 2) < 10 ^ 21) (hn_odd : Odd (b * q ^ (j + 2)))
    (hn_ab : (b * q ^ (j + 2)).Abundant)
    (hprim : ∀ d ∈ (b * q ^ (j + 2)).properDivisors, d.Deficient)
    (hcard : 5 < (b * q ^ (j + 2)).primeFactors.card)
    (hq_div : (q : ℤ) =
      (2 * ∑ d ∈ b.properDivisors, (d : ℤ)) / ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ)) + 2) :
    False := by
  set n := b * q ^ (j + 2) with hn_def
  have hb0 : b ≠ 0 := by omega
  have hq0 : q ≠ 0 := hq.ne_zero
  have hn0 : n ≠ 0 := Nat.mul_ne_zero hb0 (pow_ne_zero _ hq0)
  set k := b.factorization 3
  set c := ordCompl[3] b
  have hb_eq : b = 3 ^ k * c := (Nat.ordProj_mul_ordCompl_eq_self b 3).symm
  have hc_pos : 0 < c := Nat.ordCompl_pos 3 hb0
  have hc0 : c ≠ 0 := hc_pos.ne'
  have h3_cop_c : Nat.Coprime 3 c := Nat.coprime_ordCompl Nat.prime_three hb0
  have h3k_cop_c : Nat.Coprime (3 ^ k) c := h3_cop_c.pow_left k
  have h3_ndvd_c : ¬ 3 ∣ c := Nat.prime_three.coprime_iff_not_dvd.mp h3_cop_c
  have h3_mem_b : 3 ∈ b.primeFactors := by
    have h3dvd : 3 ∣ b := (dvd_pow_self 3 (by omega : k ≠ 0)).trans (hb_eq ▸ dvd_mul_right _ _)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hb0⟩
  have h3_lt_q : 3 < q := hlargest 3 h3_mem_b
  have h3_cop_q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
  have hc_cop_q : c.Coprime q := by
    have hcdvd : c ∣ b := hb_eq ▸ dvd_mul_left c (3 ^ k)
    exact hcop.coprime_dvd_left hcdvd
  set u := c * q ^ (j + 2) with hu_def
  have hn_eq : n = 3 ^ k * u := by rw [hn_def, hu_def, hb_eq]; ring
  have hu0 : u ≠ 0 := Nat.mul_ne_zero hc0 (pow_ne_zero _ hq0)
  have h3_cop_u : Nat.Coprime 3 u := h3_cop_c.mul_right (h3_cop_q.pow_right _)
  have h3k_cop_u : Nat.Coprime (3 ^ k) u := h3_cop_u.pow_left k
  have h3km1_cop_u : Nat.Coprime (3 ^ (k - 1)) u := h3_cop_u.pow_left (k - 1)
  -- Step 1: Abundance of n and deficiency of n / 3
  have hsig_n : sigma 1 n = sigma 1 (3 ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime h3k_cop_u]
  have hn_ab_nat : 2 * n < sigma 1 n := by
    have h := Nat.abundant_iff_sum_divisors.mp hn_ab
    rwa [← sigma_one_apply] at h
  have h4u_lt : 4 * (3 ^ k * u) < (3 * 3 ^ k - 1) * sigma 1 u := by
    have h3s := sigma_three_pow k
    have hmul : 4 * n < 2 * sigma 1 n := by omega
    rw [hsig_n, hn_eq] at hmul
    have h2s : 2 * sigma 1 (3 ^ k) = 3 * 3 ^ k - 1 := by omega
    have : 2 * (sigma 1 (3 ^ k) * sigma 1 u) = (3 * 3 ^ k - 1) * sigma 1 u := by
      rw [← mul_assoc, h2s]
    omega
  set m := 3 ^ (k - 1) * u
  have hm_mul : 3 * m = n := by
    rw [hn_eq]
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc 3 * (3 ^ (k - 1) * u) = (3 * 3 ^ (k - 1)) * u := by ring
      _ = 3 ^ k * u := by rw [hpow]
  have hm_mem : m ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨3, by omega⟩, ?_⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    omega
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_mem
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig_m : sigma 1 m = sigma 1 (3 ^ (k - 1)) * sigma 1 u :=
    isMultiplicative_sigma.map_mul_of_coprime h3km1_cop_u
  have h3s_m : 6 * sigma 1 (3 ^ (k - 1)) = 3 * 3 ^ k - 3 := by
    have h := sigma_three_pow (k - 1)
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have h3su_lt : (3 * 3 ^ k - 3) * sigma 1 u < 4 * (3 ^ k * u) := by
    have h6 : 6 * sigma 1 m < 12 * m := by omega
    rw [hsig_m, ← mul_assoc, h3s_m] at h6
    have : 12 * m = 4 * (3 ^ k * u) := by rw [← hn_eq, ← hm_mul]; ring
    omega
  have h4u_lt_3su : 4 * u < 3 * sigma 1 u := by
    by_contra hge
    push Not at hge
    have h1 : (3 * 3 ^ k - 1) * sigma 1 u ≤ 3 ^ k * (3 * sigma 1 u) := by
      have : 3 * 3 ^ k - 1 ≤ 3 * 3 ^ k := Nat.sub_le _ _
      calc (3 * 3 ^ k - 1) * sigma 1 u ≤ (3 * 3 ^ k) * sigma 1 u := Nat.mul_le_mul_right _ this
        _ = 3 ^ k * (3 * sigma 1 u) := by ring
    have h2 : 3 ^ k * (3 * sigma 1 u) ≤ 4 * (3 ^ k * u) := by
      calc 3 ^ k * (3 * sigma 1 u) ≤ 3 ^ k * (4 * u) := Nat.mul_le_mul_left (3 ^ k) hge
        _ = 4 * (3 ^ k * u) := by ring
    omega
  set A := 3 * sigma 1 u - 4 * u
  have hA_lo : sigma 1 u < 3 ^ k * A := by
    have h1 : (3 * 3 ^ k - 1) * sigma 1 u + sigma 1 u = 3 ^ k * (3 * sigma 1 u) := by
      have hpos : 1 ≤ 3 * 3 ^ k := by have := pow_pos (by decide : 0 < 3) k; omega
      zify [hpos]; ring
    have h2 : 3 ^ k * A + 4 * (3 ^ k * u) = 3 ^ k * (3 * sigma 1 u) := by
      have : A + 4 * u = 3 * sigma 1 u := Nat.sub_add_cancel (Nat.le_of_lt h4u_lt_3su)
      calc 3 ^ k * A + 4 * (3 ^ k * u) = 3 ^ k * (A + 4 * u) := by ring
        _ = 3 ^ k * (3 * sigma 1 u) := by rw [this]
    omega
  have hA_hi : 3 ^ k * A < 3 * sigma 1 u := by
    have h1 : (3 * 3 ^ k - 3) * sigma 1 u + 3 * sigma 1 u = 3 ^ k * (3 * sigma 1 u) := by
      have hpos : 3 ≤ 3 * 3 ^ k := by have := pow_pos (by decide : 0 < 3) k; omega
      zify [hpos]; ring
    have h2 : 3 ^ k * A + 4 * (3 ^ k * u) = 3 ^ k * (3 * sigma 1 u) := by
      have : A + 4 * u = 3 * sigma 1 u := Nat.sub_add_cancel (Nat.le_of_lt h4u_lt_3su)
      calc 3 ^ k * A + 4 * (3 ^ k * u) = 3 ^ k * (A + 4 * u) := by ring
        _ = 3 ^ k * (3 * sigma 1 u) := by rw [this]
    omega
  -- Step 2: k ∈ {20, 21, 22}
  have hk_cases : k = 20 ∨ k = 21 ∨ k = 22 := by
    have hA_pos : 1 ≤ A := by omega
    have h4u_ge : 3 ^ k ≤ 4 * u := by
      have h2 : 3 ^ k * A < 4 * u + A := by
        have : 3 * sigma 1 u = 4 * u + A := by omega
        omega
      have h3 : (3 ^ k - 1) * A < 4 * u := by
        have hpos : 0 < 3 ^ k := pow_pos (by decide) k
        have hmul_le : A ≤ 3 ^ k * A := Nat.le_mul_of_pos_left A hpos
        have : (3 ^ k - 1) * A + A = 3 ^ k * A := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hmul_le]
        omega
      have h4 : 3 ^ k - 1 ≤ (3 ^ k - 1) * A := Nat.le_mul_of_pos_right (3 ^ k - 1) hA_pos
      omega
    have h3_2k : 3 ^ (2 * k) < 4 * 10 ^ 21 := by
      calc 3 ^ (2 * k) = 3 ^ k * 3 ^ k := by rw [two_mul, pow_add]
        _ ≤ 3 ^ k * (4 * u) := Nat.mul_le_mul_left _ h4u_ge
        _ = 4 * n := by rw [hn_eq]; ring
        _ < 4 * 10 ^ 21 := Nat.mul_lt_mul_of_pos_left hn_lt (by decide)
    have hk_le22 : k ≤ 22 := by
      by_contra h23
      push Not at h23
      have h46 : 4 * 10 ^ 21 ≤ 3 ^ 46 := by decide
      have hpow : 3 ^ 46 ≤ 3 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  -- Step 3: Prime factor count of c, primes of c >= 5 and < q, and q >= 17
  have hodd_c : Odd c :=
    hn_odd.of_dvd_nat (by rw [hn_eq, hu_def]; exact dvd_mul_of_dvd_right (dvd_mul_right c _) _)
  have hc_pf_sub : c.primeFactors ⊆ b.primeFactors :=
    Nat.primeFactors_mono (hb_eq ▸ dvd_mul_left c (3 ^ k)) hb0
  have hc_pf_props : ∀ p ∈ c.primeFactors, p.Prime ∧ 5 ≤ p ∧ p < q := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_odd := hodd_c.of_dvd_nat hp_dvd
    have hp_ne3 : p ≠ 3 := fun heq => h3_ndvd_c (heq ▸ hp_dvd)
    exact ⟨hp_pr, odd_ge5_of_prime hp_pr hp_odd hp_ne3, hlargest p (hc_pf_sub hp)⟩
  have hn_pf_sub : n.primeFactors ⊆ insert 3 (insert q c.primeFactors) := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    rw [hn_eq, hu_def] at hp_dvd
    rcases hp_pr.dvd_mul.mp hp_dvd with h3p | hup
    · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_three).mp (hp_pr.dvd_of_dvd_pow h3p)
      simp [this]
    · rcases hp_pr.dvd_mul.mp hup with hcp | hqp
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Nat.mem_primeFactors.mpr ⟨hp_pr, hcp, hc0⟩))
      · have : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq).mp (hp_pr.dvd_of_dvd_pow hqp)
        simp [this]
  have hc_card : 4 ≤ c.primeFactors.card := by
    have hle := Finset.card_le_card hn_pf_sub
    have h1 := Finset.card_insert_le 3 (insert q c.primeFactors)
    have h2 := Finset.card_insert_le q c.primeFactors
    omega
  have hq_ge17 : 17 ≤ q := q_ge_17_of_four_primes hq hc_card hc_pf_props
  -- Step 4: 3 * sigma 1 c < 4 * c and exact formula for q
  have hb_mem : b ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨hn_def ▸ dvd_mul_right b _, ?_⟩
    have h1 : 1 < q ^ (j + 2) := one_lt_pow₀ hq.one_lt (by omega)
    rw [hn_def]
    simpa using Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < b)
  have hb_def : sigma 1 b < 2 * b := by
    have hd := hprim b hb_mem
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig_b : sigma 1 b = sigma 1 (3 ^ k) * sigma 1 c := by
    rw [hb_eq, isMultiplicative_sigma.map_mul_of_coprime h3k_cop_c]
  have h3sc_lt : 3 * sigma 1 c < 4 * c := by
    have h2b : (3 * 3 ^ k - 1) * sigma 1 c < 4 * (3 ^ k * c) := by
      have h3s := sigma_three_pow k
      have hmul : 2 * sigma 1 b < 4 * b := by omega
      rw [hsig_b, hb_eq] at hmul
      have h2s : 2 * sigma 1 (3 ^ k) = 3 * 3 ^ k - 1 := by omega
      have : 2 * (sigma 1 (3 ^ k) * sigma 1 c) = (3 * 3 ^ k - 1) * sigma 1 c := by
        rw [← mul_assoc, h2s]
      omega
    by_contra hge
    push Not at hge
    have hne : 4 * c ≠ 3 * sigma 1 c := by
      intro heq
      have h3dvd : 3 ∣ 4 * c := ⟨sigma 1 c, heq⟩
      have := (Nat.prime_three.dvd_mul.mp h3dvd).resolve_left (by decide)
      exact h3_ndvd_c this
    have hge1 : 4 * c + 1 ≤ 3 * sigma 1 c := by omega
    have h3k_lt_sc : 3 ^ k < sigma 1 c := by
      have h1 : (3 * 3 ^ k - 1) * sigma 1 c + sigma 1 c = 3 ^ k * (3 * sigma 1 c) := by
        have hpos : 1 ≤ 3 * 3 ^ k := by have := pow_pos (by decide : 0 < 3) k; omega
        zify [hpos]; ring
      have h2 : 3 ^ k * (4 * c) + 3 ^ k ≤ 3 ^ k * (3 * sigma 1 c) := by
        calc 3 ^ k * (4 * c) + 3 ^ k = 3 ^ k * (4 * c + 1) := by ring
          _ ≤ 3 ^ k * (3 * sigma 1 c) := Nat.mul_le_mul_left _ hge1
      have h3 : 4 * (3 ^ k * c) = 3 ^ k * (4 * c) := by ring
      omega
    have hc_mem : c ∈ n.properDivisors := by
      have hcdvd : c ∣ n := by rw [hn_eq, hu_def]; exact dvd_mul_of_dvd_right (dvd_mul_right c _) _
      have hclt : c < n := by
        have h1 : 1 < 3 ^ k := one_lt_pow₀ (by decide) (by omega)
        have h2 : 1 ≤ q ^ (j + 2) := Nat.one_le_pow _ _ hq.pos
        have hprod1 : 1 < 3 ^ k * q ^ (j + 2) := by
          calc 1 = 1 * 1 := by decide
            _ < 3 ^ k * 1 := Nat.mul_lt_mul_of_pos_right h1 (by decide)
            _ ≤ 3 ^ k * q ^ (j + 2) := Nat.mul_le_mul_left _ h2
        calc c = 1 * c := (one_mul c).symm
          _ < (3 ^ k * q ^ (j + 2)) * c := Nat.mul_lt_mul_of_pos_right hprod1 hc_pos
          _ = n := by rw [hn_eq, hu_def]; ring
      exact Nat.mem_properDivisors.mpr ⟨hcdvd, hclt⟩
    have hc_def : sigma 1 c < 2 * c := by
      have hd := hprim c hc_mem
      unfold Nat.Deficient at hd
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    have h3k_lt_2c : 3 ^ k < 2 * c := lt_trans h3k_lt_sc hc_def
    have hq2 : 289 ≤ q ^ (j + 2) := by
      calc 289 = 17 ^ 2 := by decide
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge17 2
        _ ≤ q ^ (j + 2) := Nat.pow_le_pow_right hq.pos (by omega)
    have h2n_big : 2 * 10 ^ 21 < 2 * n := by
      have h340 : 2 * 10 ^ 21 < 3 ^ 40 * 289 := by decide
      have h32k : 3 ^ 40 ≤ 3 ^ k * 3 ^ k := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 * 10 ^ 21 < 3 ^ 40 * 289 := h340
        _ ≤ 3 ^ k * 3 ^ k * 289 := Nat.mul_le_mul_right _ h32k
        _ ≤ 3 ^ k * (2 * c) * q ^ (j + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_of_lt h3k_lt_2c)) hq2
        _ = 2 * n := by rw [hn_eq, hu_def]; ring
    omega
  have hq_eq_nat : q = (4 * 3 ^ k * c) / (3 ^ k * (4 * c - 3 * sigma 1 c) + sigma 1 c) := by
    have hP_eq : (∑ d ∈ b.properDivisors, (d : ℤ)) = (sigma 1 b : ℤ) - (b : ℤ) := by
      have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := b)
      rw [← sigma_one_apply] at h
      have h' : (sigma 1 b : ℤ) = (∑ d ∈ b.properDivisors, (d : ℤ)) + (b : ℤ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast h
      omega
    have hD_eq : ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ)) = 2 * (b : ℤ) - (sigma 1 b : ℤ) := by
      rw [hP_eq]; ring
    have hq_int : (q : ℤ) = (2 * (b : ℤ)) / (2 * (b : ℤ) - (sigma 1 b : ℤ)) := by
      have hD_ne : (2 * (b : ℤ) - (sigma 1 b : ℤ)) ≠ 0 := by omega
      have hnum : 2 * (b : ℤ) =
          2 * ((sigma 1 b : ℤ) - (b : ℤ)) + (2 * (b : ℤ) - (sigma 1 b : ℤ)) * 2 := by ring
      calc (q : ℤ)
          = (2 * ((sigma 1 b : ℤ) - (b : ℤ))) / (2 * (b : ℤ) - (sigma 1 b : ℤ)) + 2 := by
            rw [hq_div, hD_eq, hP_eq]
        _ = (2 * ((sigma 1 b : ℤ) - (b : ℤ)) + (2 * (b : ℤ) - (sigma 1 b : ℤ)) * 2) /
              (2 * (b : ℤ) - (sigma 1 b : ℤ)) := (Int.add_mul_ediv_left _ _ hD_ne).symm
        _ = (2 * (b : ℤ)) / (2 * (b : ℤ) - (sigma 1 b : ℤ)) := by rw [← hnum]
    have hq_nat1 : q = (2 * b) / (2 * b - sigma 1 b) := by
      have hcast : ((2 * b : ℕ) : ℤ) = 2 * (b : ℤ) := by push_cast; ring
      have hcast2 : ((2 * b - sigma 1 b : ℕ) : ℤ) = 2 * (b : ℤ) - (sigma 1 b : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hb_def)]; push_cast; ring
      rw [← hcast2, ← hcast, ← Int.natCast_ediv] at hq_int
      exact Int.ofNat.inj hq_int
    have h2D_eq : 2 * (2 * b - sigma 1 b) = 3 ^ k * (4 * c - 3 * sigma 1 c) + sigma 1 c := by
      have h3s := sigma_three_pow k
      zify [le_of_lt hb_def, le_of_lt h3sc_lt]
      rw [hsig_b, hb_eq]
      push_cast
      have h3s' : 2 * (sigma 1 (3 ^ k) : ℤ) = 3 * (3 : ℤ) ^ k - 1 := by
        have : 2 * sigma 1 (3 ^ k) = 3 * 3 ^ k - 1 := by omega
        have hpos : 1 ≤ 3 * 3 ^ k := by have := pow_pos (by decide : 0 < 3) k; omega
        zify [hpos] at this
        exact this
      have hlin : 2 * (2 * ((3 : ℤ) ^ k * (c : ℤ)) - (sigma 1 (3 ^ k) : ℤ) * (sigma 1 c : ℤ)) =
          (3 : ℤ) ^ k * (4 * (c : ℤ) - 3 * (sigma 1 c : ℤ)) + (sigma 1 c : ℤ) := by
        linear_combination -(sigma 1 c : ℤ) * h3s'
      exact hlin
    calc q = (2 * b) / (2 * b - sigma 1 b) := hq_nat1
      _ = (2 * (2 * b)) / (2 * (2 * b - sigma 1 b)) :=
          (Nat.mul_div_mul_left (2 * b) (2 * b - sigma 1 b) (by decide)).symm
      _ = (4 * 3 ^ k * c) / (3 ^ k * (4 * c - 3 * sigma 1 c) + sigma 1 c) := by
          rw [h2D_eq, hb_eq]; ring_nf
  -- Step 5: Assemble the factor list of c and invoke `goDfs_sound`!
  let cs := c.primeFactors.sort.map fun p => (p, c.factorization p)
  have hcs_prod : listProd cs = c := (sorted_factorization_eq hc0).1
  have hcs_sig : listSigma cs = sigma 1 c := (sorted_factorization_eq hc0).2
  have hsig_u : sigma 1 u = sigma 1 c * sigma 1 (q ^ (j + 2)) :=
    isMultiplicative_sigma.map_mul_of_coprime (hc_cop_q.pow_right _)
  have hqs_prod : listProd (cs ++ [(q, j + 2)]) = u := by
    rw [listProd_append, hcs_prod]
    simp [listProd, hu_def]
  have hqs_sig : listSigma (cs ++ [(q, j + 2)]) = sigma 1 u := by
    rw [listSigma_append, hcs_sig, hsig_u]
    simp [listSigma]
  have hcs_sort_pw : c.primeFactors.sort.Pairwise (· < ·) :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  have hqs_pw : ((cs ++ [(q, j + 2)]).map Prod.fst).Pairwise (· < ·) := by
    have hmap : (cs ++ [(q, j + 2)]).map Prod.fst = c.primeFactors.sort ++ [q] := by
      simp [cs, Function.comp_def]
    rw [hmap, List.pairwise_append]
    refine ⟨hcs_sort_pw, by simp, ?_⟩
    intro p hp r hr
    simp only [List.mem_singleton] at hr
    subst hr
    have hp_mem : p ∈ c.primeFactors := by simpa using hp
    exact (hc_pf_props p hp_mem).2.2
  have hqs_pr : ∀ pe ∈ cs ++ [(q, j + 2)], pe.1.Prime ∧ 1 ≤ pe.2 := by
    intro pe hpe
    rcases List.mem_append.mp hpe with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
      have hp_mem : p ∈ c.primeFactors := by simpa using hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp_mem
      exact ⟨hp_pr, hp_pr.factorization_pos_of_dvd hc0 hp_dvd⟩
    · simp only [List.mem_singleton] at h2
      subst h2
      exact ⟨hq, by omega⟩
  have hom : 5 ≤ 0 + (cs ++ [(q, j + 2)]).length := by
    have hlen : cs.length = c.primeFactors.card := by
      simp [cs]
    simp only [List.length_append, List.length_singleton, hlen]
    omega
  have hhead : ∀ p rest, primesList = p :: rest → ∀ pe,
      (cs ++ [(q, j + 2)]).head? = some pe → p ≤ pe.1 := by
    intro p rest hpl pe hpe
    have hp5 : p = 5 := by
      have : primesList.head? = some 5 := rfl
      rw [hpl] at this
      simpa using this
    subst hp5
    have hmem : pe ∈ cs ++ [(q, j + 2)] := List.mem_of_head? hpe
    rcases List.mem_append.mp hmem with h1 | h2
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h1
      have hp'_mem : p' ∈ c.primeFactors := by simpa using hp'
      exact (hc_pf_props p' hp'_mem).2.1
    · simp only [List.mem_singleton] at h2
      subst h2
      omega
  exact goDfs_sound validPrimeTail_primesList goDfs_primesList (by decide) hk_cases hq
    hqs_pr hqs_pw hom hhead (by simp)
    (by simpa only [one_mul, hcs_prod, hcs_sig] using h3sc_lt)
    (by simpa only [one_mul, hcs_prod, hcs_sig] using hq_eq_nat)
    (by simpa only [one_mul, hqs_prod, ← hn_eq] using hn_lt)
    (by simpa only [one_mul, hqs_prod, hqs_sig] using h4u_lt_3su)
    (by simpa only [one_mul, hqs_prod, hqs_sig] using hA_lo)
    (by simpa only [one_mul, hqs_prod, hqs_sig] using hA_hi)

end OddWeirdHighV3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro b q j h20 hb1 hq _ hcop hlargest
  dsimp only
  intro hn_lt hn_odd hn_ab hprim _ hcard _ _ hq_div _ _ _ _ _ _
  exact False.elim (OddWeirdHighV3.main_false h20 hb1 hq hcop hlargest hn_lt hn_odd hn_ab hprim hcard hq_div)
