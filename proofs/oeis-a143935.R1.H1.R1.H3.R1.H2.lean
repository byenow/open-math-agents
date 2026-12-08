import OMAReductions.R_oeis_a143935_R1_H1_R1_H3_R1

namespace A143935H2

/-! ### Part 1: Fast kernel arithmetic and soundness lemmas -/

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

private def fastPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      match Nat.beq e 1 with
      | true => Nat.mul acc b
      | false =>
        let acc' := match Nat.beq (Nat.mod e 2) 1 with
          | true => Nat.mul acc b
          | false => acc
        fastPowAux k (Nat.mul b b) (Nat.div e 2) acc'

private def fastPow (b e : ℕ) : ℕ := fastPowAux 14 b e 1

private lemma fastPowAux_eq : ∀ k b e acc : ℕ, e < 2 ^ k → fastPowAux k b e acc = acc * b ^ e := by
  intro k
  induction k with
  | zero =>
    intro b e acc he
    have he0 : e = 0 := by omega
    subst he0
    simp [fastPowAux]
  | succ k ih =>
    intro b e acc he
    unfold fastPowAux
    cases h0 : Nat.beq e 0
    · have he0 : e ≠ 0 := Nat.ne_of_beq_eq_false h0
      cases h1 : Nat.beq e 1
      · have he1 : e ≠ 1 := Nat.ne_of_beq_eq_false h1
        have hlt : e / 2 < 2 ^ k := by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        cases hm : Nat.beq (Nat.mod e 2) 1
        · have heven : e % 2 = 0 := by
            have : e % 2 ≠ 1 := Nat.ne_of_beq_eq_false hm
            omega
          simp only [nat_mul_eq, nat_div_eq]
          rw [ih (b * b) (e / 2) acc hlt]
          have hdiv : e = 2 * (e / 2) := by omega
          conv_rhs => rw [hdiv, pow_mul, sq]
        · have hodd : e % 2 = 1 := Nat.eq_of_beq_eq_true hm
          simp only [nat_mul_eq, nat_div_eq]
          rw [ih (b * b) (e / 2) (acc * b) hlt]
          have hdiv : e = 2 * (e / 2) + 1 := by omega
          conv_rhs => rw [hdiv, pow_succ, pow_mul, sq]
          ring
      · have he1 : e = 1 := Nat.eq_of_beq_eq_true h1
        subst he1
        simp
    · have he0 : e = 0 := Nat.eq_of_beq_eq_true h0
      subst he0
      simp

private lemma fastPow_eq (b e : ℕ) (he : e < 16384) : fastPow b e = b ^ e := by
  unfold fastPow
  rw [fastPowAux_eq 14 b e 1 (by omega), one_mul]

private def powMod64 (b e m : ℕ) : ℕ :=
  let b := Nat.mod b m
  let d0 := Nat.mod e 64; let e1 := Nat.div e 64
  let d1 := Nat.mod e1 64; let e2 := Nat.div e1 64
  let d2 := Nat.mod e2 64; let e3 := Nat.div e2 64
  let d3 := Nat.mod e3 64; let d4 := Nat.div e3 64
  let r := Nat.mod (Nat.pow b d4) m
  let r := Nat.mod (Nat.mul (Nat.mod (Nat.pow r 64) m) (Nat.mod (Nat.pow b d3) m)) m
  let r := Nat.mod (Nat.mul (Nat.mod (Nat.pow r 64) m) (Nat.mod (Nat.pow b d2) m)) m
  let r := Nat.mod (Nat.mul (Nat.mod (Nat.pow r 64) m) (Nat.mod (Nat.pow b d1) m)) m
  Nat.mod (Nat.mul (Nat.mod (Nat.pow r 64) m) (Nat.mod (Nat.pow b d0) m)) m

private lemma mod_pow_step (b x d m : ℕ) :
    ((((b ^ x) % m) ^ 64 % m) * (((b % m) ^ d) % m)) % m = (b ^ (64 * x + d)) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
  conv_lhs =>
    rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, Nat.pow_mod (b % m), Nat.mod_mod, ← Nat.pow_mod]
  rw [← Nat.mul_mod, ← pow_mul, mul_comm x 64, ← pow_add]

private lemma powMod64_eq (b e m : ℕ) : powMod64 b e m = (b ^ e) % m := by
  unfold powMod64
  simp only [nat_mod_eq, nat_div_eq, nat_mul_eq, nat_pow_eq]
  set d0 := e % 64
  set e1 := e / 64
  set d1 := e1 % 64
  set e2 := e1 / 64
  set d2 := e2 % 64
  set e3 := e2 / 64
  set d3 := e3 % 64
  set d4 := e3 / 64
  have hd4 : e3 = 64 * d4 + d3 := by omega
  have hd3 : e2 = 64 * e3 + d2 := by omega
  have hd2 : e1 = 64 * e2 + d1 := by omega
  have hd1 : e = 64 * e1 + d0 := by omega
  have hbase : ((b % m) ^ d4) % m = (b ^ d4) % m := by
    rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
  rw [hbase, mod_pow_step, ← hd4, mod_pow_step, ← hd3, mod_pow_step, ← hd2, mod_pow_step, ← hd1]

private def geomSumAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, q, r, m =>
    match Nat.beq q 0 with
    | true => 0
    | false =>
      let r2 := Nat.mod (Nat.mul r r) m
      let half := geomSumAux k (Nat.div q 2) r2 m
      let evenPart := Nat.mod (Nat.mul (Nat.add 1 r) half) m
      match Nat.beq (Nat.mod q 2) 0 with
      | true => evenPart
      | false => Nat.mod (Nat.add 1 (Nat.mul r evenPart)) m

private def geomSum (q r m : ℕ) : ℕ := geomSumAux 8 q r m

private lemma geom_sum_two_mul (j r : ℕ) :
    (∑ i ∈ Finset.range (2 * j), r ^ i) = (1 + r) * ∑ i ∈ Finset.range j, (r * r) ^ i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hp : (r * r) ^ j = r ^ (2 * j) := by rw [← sq, ← pow_mul]
    rw [hp, pow_succ]
    ring

private lemma geom_sum_two_mul_add_one (j r : ℕ) :
    (∑ i ∈ Finset.range (2 * j + 1), r ^ i) = 1 + r * ∑ i ∈ Finset.range (2 * j), r ^ i := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_succ', ← Finset.mul_sum]
  ring

private lemma geomSumAux_eq : ∀ k q r m : ℕ, q < 2 ^ k →
    geomSumAux k q r m = (∑ i ∈ Finset.range q, r ^ i) % m := by
  intro k
  induction k with
  | zero =>
    intro q r m hq
    have hq0 : q = 0 := by omega
    subst hq0
    simp [geomSumAux]
  | succ k ih =>
    intro q r m hq
    unfold geomSumAux
    cases h0 : Nat.beq q 0
    · have hq0 : q ≠ 0 := Nat.ne_of_beq_eq_false h0
      have hlt : q / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      simp only [nat_mod_eq, nat_div_eq, nat_mul_eq, nat_add_eq]
      rw [ih (q / 2) ((r * r) % m) m hlt]
      have hsum_mod : (∑ i ∈ Finset.range (q / 2), ((r * r) % m) ^ i) % m =
          (∑ i ∈ Finset.range (q / 2), (r * r) ^ i) % m := by
        rw [Finset.sum_nat_mod]
        conv_rhs => rw [Finset.sum_nat_mod]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
      rw [hsum_mod]
      have heven_mod : ((1 + r) * ((∑ i ∈ Finset.range (q / 2), (r * r) ^ i) % m)) % m =
          (∑ i ∈ Finset.range (2 * (q / 2)), r ^ i) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, geom_sum_two_mul]
      cases hm : Nat.beq (q % 2) 0
      · have hodd : q = 2 * (q / 2) + 1 := by
          have : q % 2 ≠ 0 := Nat.ne_of_beq_eq_false hm
          omega
        rw [heven_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
            ← geom_sum_two_mul_add_one, ← hodd]
      · have heven : q = 2 * (q / 2) := by
          have : q % 2 = 0 := Nat.eq_of_beq_eq_true hm
          omega
        rw [heven_mod, ← heven]
    · have hq0 : q = 0 := Nat.eq_of_beq_eq_true h0
      subst hq0
      simp

private lemma geomSum_eq (q r m : ℕ) (hq : q < 256) :
    geomSum q r m = (∑ i ∈ Finset.range q, r ^ i) % m :=
  geomSumAux_eq 8 q r m (by omega)

private def extractPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, q, m, acc =>
    match Nat.beq (Nat.mod m q) 0 with
    | true => extractPowAux k q (Nat.div m q) (Nat.mul acc q)
    | false => acc

private def extractPow (q m : ℕ) : ℕ := extractPowAux 26 q m 1

private lemma extractPowAux_spec : ∀ k q m acc e0 : ℕ,
    acc = q ^ e0 → ∃ e : ℕ, extractPowAux k q m acc = q ^ (e0 + e) ∧ q ^ e ∣ m := by
  intro k
  induction k with
  | zero =>
    intro q m acc e0 hacc
    exact ⟨0, by simp [extractPowAux, hacc], one_dvd m⟩
  | succ k ih =>
    intro q m acc e0 hacc
    unfold extractPowAux
    cases hm : Nat.beq (Nat.mod m q) 0
    · exact ⟨0, by simp [hacc], one_dvd m⟩
    · have hmq : m % q = 0 := Nat.eq_of_beq_eq_true hm
      have hdvd : q ∣ m := Nat.dvd_of_mod_eq_zero hmq
      have hacc' : acc * q = q ^ (e0 + 1) := by rw [hacc, pow_succ]
      obtain ⟨e, heq, hde⟩ := ih q (m / q) (acc * q) (e0 + 1) hacc'
      refine ⟨e + 1, ?_, ?_⟩
      · simp only [nat_div_eq, nat_mul_eq]
        rw [heq]; congr 1; omega
      · rw [pow_succ']
        have hmul : q * (m / q) = m := Nat.mul_div_cancel' hdvd
        rw [← hmul]
        exact mul_dvd_mul_left q hde

private lemma extractPow_spec (q m : ℕ) :
    ∃ e : ℕ, extractPow q m = q ^ e ∧ q ^ e ∣ m := by
  obtain ⟨e, heq, hdvd⟩ := extractPowAux_spec 26 q m 1 0 rfl
  exact ⟨e, by simpa [extractPow] using heq, hdvd⟩

/-! ### Part 2: Cyclotomic Pocklington primality theorem -/

private lemma order_pow_dvd_of_geomSum {p a q e l : ℕ}
    (hp : 1 < p) (hq : q.Prime) (hl : l.Prime) (hlp : l ∣ p)
    (hqd : q ∣ p - 1) (hqe : q ^ e ∣ p - 1)
    (hgs : (∑ i ∈ Finset.range q, ((a ^ ((p - 1) / q)) % p) ^ i) % p = 0) :
    let _ : Fact l.Prime := ⟨hl⟩
    (a : ZMod l) ^ (p - 1) = 1 ∧ q ^ e ∣ orderOf (a : ZMod l) := by
  have : Fact l.Prime := ⟨hl⟩
  have hpdvd : p ∣ ∑ i ∈ Finset.range q, ((a ^ ((p - 1) / q)) % p) ^ i :=
    Nat.dvd_of_mod_eq_zero hgs
  have hldvd : l ∣ ∑ i ∈ Finset.range q, ((a ^ ((p - 1) / q)) % p) ^ i :=
    dvd_trans hlp hpdvd
  have hcast_sum : ((∑ i ∈ Finset.range q, ((a ^ ((p - 1) / q)) % p) ^ i : ℕ) : ZMod l) = 0 :=
    (ZMod.natCast_eq_zero_iff _ l).mpr hldvd
  have hmod_cast : (((a ^ ((p - 1) / q)) % p : ℕ) : ZMod l) = (a : ZMod l) ^ ((p - 1) / q) := by
    have hdiv : a ^ ((p - 1) / q) = p * (a ^ ((p - 1) / q) / p) + (a ^ ((p - 1) / q)) % p :=
      (Nat.div_add_mod _ _).symm
    have h0 : (p : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff p l).mpr hlp
    have hc := congrArg (fun x : ℕ => (x : ZMod l)) hdiv
    push_cast at hc
    rw [h0, zero_mul, zero_add] at hc
    exact hc.symm
  have hsum0 : ∑ i ∈ Finset.range q, ((a : ZMod l) ^ ((p - 1) / q)) ^ i = 0 := by
    push_cast at hcast_sum
    simpa [hmod_cast] using hcast_sum
  have hpow1 : (a : ZMod l) ^ (p - 1) = 1 := by
    have hgm := geom_sum_mul ((a : ZMod l) ^ ((p - 1) / q)) q
    rw [hsum0, zero_mul] at hgm
    have h1 : ((a : ZMod l) ^ ((p - 1) / q)) ^ q = 1 := sub_eq_zero.mp hgm.symm
    rw [← pow_mul, Nat.div_mul_cancel hqd] at h1
    exact h1
  have hne1 : (a : ZMod l) ^ ((p - 1) / q) ≠ 1 := by
    intro h1
    rw [h1] at hsum0
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum0
    have hlq : l ∣ q := (ZMod.natCast_eq_zero_iff q l).mp hsum0
    have heq : l = q := (hq.eq_one_or_self_of_dvd l hlq).resolve_left hl.ne_one
    subst heq
    have h1dvd : l ∣ 1 := by
      have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hqd).mp (by rw [hsub]; exact hlp)
    exact hl.not_dvd_one h1dvd
  refine ⟨hpow1, ?_⟩
  set d := orderOf (a : ZMod l)
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow1
  have hd_ndvd : ¬ d ∣ (p - 1) / q := by
    intro h
    exact hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  obtain ⟨t, ht⟩ := hd_dvd
  have hqt : ¬ q ∣ t := by
    intro hqdt
    obtain ⟨t', rfl⟩ := hqdt
    apply hd_ndvd
    refine ⟨t', ?_⟩
    have hmul : q * (d * t') = p - 1 := by rw [ht]; ring
    rw [← hmul, Nat.mul_div_cancel_left _ hq.pos]
  have hcop : Nat.Coprime (q ^ e) t := (hq.coprime_iff_not_dvd.mpr hqt).pow_left e
  rw [ht] at hqe
  exact hcop.dvd_of_dvd_mul_right hqe

private lemma prime_of_cyclotomic_one {p a q : ℕ}
    (hp : 1 < p) (hq : q.Prime) (hq_lt : q < 256)
    (hqd : Nat.mod (p - 1) q = 0)
    (hF : p < extractPow q (p - 1) * extractPow q (p - 1))
    (hgs : geomSum q (powMod64 a ((p - 1) / q) p) p = 0) :
    Nat.Prime p := by
  obtain ⟨e, hpw, hqe⟩ := extractPow_spec q (p - 1)
  have hqd' : q ∣ p - 1 := Nat.dvd_of_mod_eq_zero hqd
  have hpm : powMod64 a ((p - 1) / q) p = (a ^ ((p - 1) / q)) % p :=
    powMod64_eq a ((p - 1) / q) p
  have hgs' : (∑ i ∈ Finset.range q, ((a ^ ((p - 1) / q)) % p) ^ i) % p = 0 := by
    rw [← hpm, ← geomSum_eq q _ p hq_lt, hgs]
  by_contra hnp
  set l := p.minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  have hlp : l ∣ p := Nat.minFac_dvd p
  have hlsq : l * l ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨hpow1, hqe_dvd⟩ := order_pow_dvd_of_geomSum hp hq hl hlp hqd' hqe hgs'
  have ha0 : (a : ZMod l) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at hpow1
    exact zero_ne_one hpow1
  have hflt : (a : ZMod l) ^ (l - 1) = 1 := by
    simpa [ZMod.card] using ZMod.pow_card_sub_one_eq_one ha0
  have hd_dvd : orderOf (a : ZMod l) ∣ l - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hF_dvd : q ^ e ∣ l - 1 := dvd_trans hqe_dvd hd_dvd
  have hlpos : 0 < l - 1 := by have := hl.two_le; omega
  have hF_le : q ^ e ≤ l - 1 := Nat.le_of_dvd hlpos hF_dvd
  have hF_le_l : q ^ e ≤ l := le_trans hF_le (Nat.sub_le l 1)
  have hsq : q ^ e * q ^ e ≤ l * l := Nat.mul_le_mul hF_le_l hF_le_l
  rw [hpw] at hF
  omega

private lemma prime_of_cyclotomic_two {p a q1 q2 : ℕ}
    (hp : 1 < p)
    (hq1 : q1.Prime) (hq1_lt : q1 < 256)
    (hq2 : q2.Prime) (hq2_lt : q2 < 256) (hne : q1 ≠ q2)
    (hq1d : Nat.mod (p - 1) q1 = 0) (hq2d : Nat.mod (p - 1) q2 = 0)
    (hF : p < (extractPow q1 (p - 1) * extractPow q2 (p - 1)) *
              (extractPow q1 (p - 1) * extractPow q2 (p - 1)))
    (hgs1 : geomSum q1 (powMod64 a ((p - 1) / q1) p) p = 0)
    (hgs2 : geomSum q2 (powMod64 a ((p - 1) / q2) p) p = 0) :
    Nat.Prime p := by
  obtain ⟨e1, hpw1, hq1e⟩ := extractPow_spec q1 (p - 1)
  obtain ⟨e2, hpw2, hq2e⟩ := extractPow_spec q2 (p - 1)
  have hq1d' : q1 ∣ p - 1 := Nat.dvd_of_mod_eq_zero hq1d
  have hq2d' : q2 ∣ p - 1 := Nat.dvd_of_mod_eq_zero hq2d
  have hpm1 : powMod64 a ((p - 1) / q1) p = (a ^ ((p - 1) / q1)) % p :=
    powMod64_eq a ((p - 1) / q1) p
  have hpm2 : powMod64 a ((p - 1) / q2) p = (a ^ ((p - 1) / q2)) % p :=
    powMod64_eq a ((p - 1) / q2) p
  have hgs1' : (∑ i ∈ Finset.range q1, ((a ^ ((p - 1) / q1)) % p) ^ i) % p = 0 := by
    rw [← hpm1, ← geomSum_eq q1 _ p hq1_lt, hgs1]
  have hgs2' : (∑ i ∈ Finset.range q2, ((a ^ ((p - 1) / q2)) % p) ^ i) % p = 0 := by
    rw [← hpm2, ← geomSum_eq q2 _ p hq2_lt, hgs2]
  by_contra hnp
  set l := p.minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  have hlp : l ∣ p := Nat.minFac_dvd p
  have hlsq : l * l ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨hpow1, hq1_ord⟩ := order_pow_dvd_of_geomSum hp hq1 hl hlp hq1d' hq1e hgs1'
  obtain ⟨_, hq2_ord⟩ := order_pow_dvd_of_geomSum hp hq2 hl hlp hq2d' hq2e hgs2'
  have hcop : Nat.Coprime (q1 ^ e1) (q2 ^ e2) :=
    ((Nat.coprime_primes hq1 hq2).mpr hne).pow e1 e2
  have hF_ord : q1 ^ e1 * q2 ^ e2 ∣ orderOf (a : ZMod l) := hcop.mul_dvd_of_dvd_of_dvd hq1_ord hq2_ord
  have ha0 : (a : ZMod l) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at hpow1
    exact zero_ne_one hpow1
  have hflt : (a : ZMod l) ^ (l - 1) = 1 := by
    simpa [ZMod.card] using ZMod.pow_card_sub_one_eq_one ha0
  have hd_dvd : orderOf (a : ZMod l) ∣ l - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hF_dvd : q1 ^ e1 * q2 ^ e2 ∣ l - 1 := dvd_trans hF_ord hd_dvd
  have hlpos : 0 < l - 1 := by have := hl.two_le; omega
  have hF_le : q1 ^ e1 * q2 ^ e2 ≤ l - 1 := Nat.le_of_dvd hlpos hF_dvd
  have hF_le_l : q1 ^ e1 * q2 ^ e2 ≤ l := le_trans hF_le (Nat.sub_le l 1)
  have hsq : (q1 ^ e1 * q2 ^ e2) * (q1 ^ e1 * q2 ^ e2) ≤ l * l := Nat.mul_le_mul hF_le_l hF_le_l
  rw [hpw1, hpw2] at hF
  omega

/-! ### Part 3: Convexity bounds for the power inequalities -/

private lemma rpow_le_of_nat_pow_le {x y e1 e2 : ℕ} (h : x ^ e1 ≤ y ^ e2) (he2 : 0 < e2) :
    (x : ℝ) ^ ((e1 : ℝ) / (e2 : ℝ)) ≤ (y : ℝ) := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have he2_ne : (e2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ((x : ℝ) ^ ((e1 : ℝ) / (e2 : ℝ))) ^ e2 ≤ (y : ℝ) ^ e2 := by
    rw [← Real.rpow_natCast ((x : ℝ) ^ _), ← Real.rpow_mul hx0, div_mul_cancel₀ _ he2_ne,
        Real.rpow_natCast]
    exact_mod_cast h
  exact le_of_pow_le_pow_left₀ (by omega) hy0 hpow

private lemma le_rpow_of_nat_pow_le {x y e1 e2 : ℕ} (h : y ^ e2 ≤ x ^ e1) (he2 : 0 < e2) :
    (y : ℝ) ≤ (x : ℝ) ^ ((e1 : ℝ) / (e2 : ℝ)) := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hr0 : (0 : ℝ) ≤ (x : ℝ) ^ ((e1 : ℝ) / (e2 : ℝ)) := Real.rpow_nonneg hx0 _
  have he2_ne : (e2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (y : ℝ) ^ e2 ≤ ((x : ℝ) ^ ((e1 : ℝ) / (e2 : ℝ))) ^ e2 := by
    rw [← Real.rpow_natCast ((x : ℝ) ^ _), ← Real.rpow_mul hx0, div_mul_cancel₀ _ he2_ne,
        Real.rpow_natCast]
    exact_mod_cast h
  exact le_of_pow_le_pow_left₀ (by omega) hr0 hpow

private lemma nat_pow_le_of_rpow_le {x y e1 e2 : ℕ}
    (h : (x : ℝ) ^ ((e1 : ℝ) / (e2 : ℝ)) ≤ (y : ℝ)) (he2 : 0 < e2) : x ^ e1 ≤ y ^ e2 := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hr0 : (0 : ℝ) ≤ (x : ℝ) ^ ((e1 : ℝ) / (e2 : ℝ)) := Real.rpow_nonneg hx0 _
  have he2_ne : (e2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ((x : ℝ) ^ ((e1 : ℝ) / (e2 : ℝ))) ^ e2 ≤ (y : ℝ) ^ e2 :=
    pow_le_pow_left₀ hr0 h e2
  rw [← Real.rpow_natCast ((x : ℝ) ^ _), ← Real.rpow_mul hx0, div_mul_cancel₀ _ he2_ne,
      Real.rpow_natCast] at hpow
  exact_mod_cast hpow

private lemma nat_pow_le_of_le_rpow {x y e1 e2 : ℕ}
    (h : (y : ℝ) ≤ (x : ℝ) ^ ((e1 : ℝ) / (e2 : ℝ))) (he2 : 0 < e2) : y ^ e2 ≤ x ^ e1 := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have he2_ne : (e2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (y : ℝ) ^ e2 ≤ ((x : ℝ) ^ ((e1 : ℝ) / (e2 : ℝ))) ^ e2 :=
    pow_le_pow_left₀ hy0 h e2
  rw [← Real.rpow_natCast ((x : ℝ) ^ _), ← Real.rpow_mul hx0, div_mul_cancel₀ _ he2_ne,
      Real.rpow_natCast] at hpow
  exact_mod_cast hpow

private lemma lower_bound_secant {a d A B p : ℕ} (hd : d ≤ 64)
    (hA : a ^ 3089 ≤ A ^ 1768) (hB : (a + 64) ^ 3089 ≤ B ^ 1768)
    (hp : ((64 - d) * A + d * B + 63) / 64 ≤ p) :
    (a + d) ^ 3089 ≤ p ^ 1768 := by
  have hlin : (64 - d) * A + d * B ≤ 64 * p := by omega
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ ((3089 : ℝ) / 1768)) :=
    convexOn_rpow (by norm_num)
  have ht1 : (0 : ℝ) ≤ ((64 - d : ℕ) : ℝ) / 64 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have ht2 : (0 : ℝ) ≤ (d : ℝ) / 64 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have ht_sum : ((64 - d : ℕ) : ℝ) / 64 + (d : ℝ) / 64 = 1 := by
    have : ((64 - d : ℕ) : ℝ) = 64 - (d : ℝ) := Nat.cast_sub hd
    rw [this]; ring
  have hpt : (((64 - d : ℕ) : ℝ) / 64) * (a : ℝ) + ((d : ℝ) / 64) * ((a + 64 : ℕ) : ℝ) =
      ((a + d : ℕ) : ℝ) := by
    have : ((64 - d : ℕ) : ℝ) = 64 - (d : ℝ) := Nat.cast_sub hd
    push_cast; rw [this]; ring
  have hcv := hconv.2 (Set.mem_Ici.mpr (Nat.cast_nonneg a))
    (Set.mem_Ici.mpr (Nat.cast_nonneg (a + 64))) ht1 ht2 ht_sum
  simp only [smul_eq_mul] at hcv
  rw [hpt] at hcv
  have hAr : (a : ℝ) ^ ((3089 : ℝ) / 1768) ≤ (A : ℝ) := by
    simpa using rpow_le_of_nat_pow_le hA (Nat.zero_lt_succ 1767)
  have hBr : ((a + 64 : ℕ) : ℝ) ^ ((3089 : ℝ) / 1768) ≤ (B : ℝ) := by
    simpa using rpow_le_of_nat_pow_le hB (Nat.zero_lt_succ 1767)
  have hlinR : ((64 - d : ℕ) : ℝ) * (A : ℝ) + (d : ℝ) * (B : ℝ) ≤ 64 * (p : ℝ) := by
    exact_mod_cast hlin
  have hrp : ((a + d : ℕ) : ℝ) ^ ((3089 : ℝ) / 1768) ≤ (p : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hAr ht1
    have h2 := mul_le_mul_of_nonneg_left hBr ht2
    linarith
  exact nat_pow_le_of_rpow_le hrp (by omega)

private lemma upper_bound_chord {m0 d A0 B0 p : ℕ}
    (hA0 : m0 ^ 4941 ≤ A0 ^ 2828) (hB0 : B0 ^ 2828 ≤ (m0 + 64) ^ 4941)
    (hAB : A0 ≤ B0) (hp : p ≤ B0 + ((B0 - A0) * d) / 64) :
    p ^ 2828 ≤ (m0 + 64 + d) ^ 4941 := by
  have hlin : 64 * p + d * A0 ≤ (64 + d) * B0 := by
    have h1 : ((B0 - A0) * d) / 64 * 64 ≤ (B0 - A0) * d := Nat.div_mul_le_self _ _
    have h2 : 64 * p ≤ 64 * B0 + (B0 - A0) * d := by omega
    have h3 : (B0 - A0) * d + d * A0 = d * B0 := by
      rw [mul_comm (B0 - A0) d, ← Nat.mul_add, Nat.sub_add_cancel hAB]
    have h4 : 64 * B0 + d * B0 = (64 + d) * B0 := by ring
    omega
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ ((4941 : ℝ) / 2828)) :=
    convexOn_rpow (by norm_num)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hden : (0 : ℝ) < (64 : ℝ) + (d : ℝ) := by linarith
  have hden_ne : (64 : ℝ) + (d : ℝ) ≠ 0 := hden.ne'
  have ht1 : (0 : ℝ) ≤ (d : ℝ) / (64 + (d : ℝ)) := div_nonneg hd0 hden.le
  have ht2 : (0 : ℝ) ≤ (64 : ℝ) / (64 + (d : ℝ)) := div_nonneg (by norm_num) hden.le
  have ht_sum : (d : ℝ) / (64 + (d : ℝ)) + (64 : ℝ) / (64 + (d : ℝ)) = 1 := by
    rw [← add_div, add_comm (d : ℝ) 64, div_self hden_ne]
  have hpt : ((d : ℝ) / (64 + (d : ℝ))) * (m0 : ℝ) +
      ((64 : ℝ) / (64 + (d : ℝ))) * ((m0 + 64 + d : ℕ) : ℝ) = ((m0 + 64 : ℕ) : ℝ) := by
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden_ne]
    ring
  have hcv := hconv.2 (Set.mem_Ici.mpr (Nat.cast_nonneg m0))
    (Set.mem_Ici.mpr (Nat.cast_nonneg (m0 + 64 + d))) ht1 ht2 ht_sum
  simp only [smul_eq_mul] at hcv
  rw [hpt] at hcv
  have hA0r : (m0 : ℝ) ^ ((4941 : ℝ) / 2828) ≤ (A0 : ℝ) := by
    simpa using rpow_le_of_nat_pow_le hA0 (Nat.zero_lt_succ 2827)
  have hB0r : (B0 : ℝ) ≤ ((m0 + 64 : ℕ) : ℝ) ^ ((4941 : ℝ) / 2828) := by
    simpa using le_rpow_of_nat_pow_le hB0 (Nat.zero_lt_succ 2827)
  have hcv2 : (64 + (d : ℝ)) * ((m0 + 64 : ℕ) : ℝ) ^ ((4941 : ℝ) / 2828) ≤
      (d : ℝ) * (m0 : ℝ) ^ ((4941 : ℝ) / 2828) +
      64 * ((m0 + 64 + d : ℕ) : ℝ) ^ ((4941 : ℝ) / 2828) := by
    have hmul := mul_le_mul_of_nonneg_left hcv hden.le
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden_ne, ← mul_assoc, mul_div_cancel₀ _ hden_ne] at hmul
    exact hmul
  have hlinR : 64 * (p : ℝ) + (d : ℝ) * (A0 : ℝ) ≤ (64 + (d : ℝ)) * (B0 : ℝ) := by
    exact_mod_cast hlin
  have h1 : (64 + (d : ℝ)) * (B0 : ℝ) ≤
      (64 + (d : ℝ)) * ((m0 + 64 : ℕ) : ℝ) ^ ((4941 : ℝ) / 2828) :=
    mul_le_mul_of_nonneg_left hB0r hden.le
  have h2 : (d : ℝ) * (m0 : ℝ) ^ ((4941 : ℝ) / 2828) ≤ (d : ℝ) * (A0 : ℝ) :=
    mul_le_mul_of_nonneg_left hA0r hd0
  have hrp : (p : ℝ) ≤ ((m0 + 64 + d : ℕ) : ℝ) ^ ((4941 : ℝ) / 2828) := by linarith
  exact nat_pow_le_of_le_rpow hrp (by omega)

/-! ### Part 4: Certificate checker and soundness -/

private def smallPrime : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | 7 => 19
  | 8 => 23
  | 9 => 29
  | 10 => 31
  | 11 => 37
  | 12 => 41
  | 13 => 43
  | 14 => 47
  | 15 => 53
  | 16 => 59
  | 17 => 61
  | 18 => 67
  | 19 => 71
  | 20 => 73
  | 21 => 79
  | 22 => 83
  | 23 => 89
  | 24 => 97
  | 25 => 101
  | 26 => 103
  | 27 => 107
  | 28 => 109
  | 29 => 113
  | 30 => 127
  | 31 => 131
  | 32 => 137
  | 33 => 139
  | 34 => 149
  | 35 => 151
  | 36 => 157
  | 37 => 163
  | 38 => 167
  | 39 => 173
  | 40 => 179
  | 41 => 181
  | 42 => 191
  | 43 => 193
  | 44 => 197
  | 45 => 199
  | 46 => 211
  | 47 => 223
  | 48 => 227
  | 49 => 229
  | 50 => 233
  | 51 => 239
  | 52 => 241
  | 53 => 251
  | _ => 2

private def baseVal : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | 7 => 19
  | 8 => 23
  | 9 => 29
  | 10 => 31
  | 11 => 37
  | 12 => 41
  | 13 => 43
  | 14 => 47
  | 15 => 53
  | _ => 2

private lemma lt_of_blt_eq_true {a b : ℕ} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private def isPrimeUnder256 (n : ℕ) : Bool :=
  Nat.ble 2 n && Nat.blt n 256 &&
  (List.range 16).all (fun d => Nat.blt d 2 || Nat.blt n (Nat.mul d d) || !(Nat.beq (Nat.mod n d) 0))

private lemma prime_of_isPrimeUnder256 {n : ℕ} (h : isPrimeUnder256 n = true) :
    n.Prime ∧ n < 256 := by
  unfold isPrimeUnder256 at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h2b, hltb⟩, hall⟩ := h
  have h2 : 2 ≤ n := Nat.le_of_ble_eq_true h2b
  have hlt : n < 256 := lt_of_blt_eq_true hltb
  refine ⟨?_, hlt⟩
  by_contra hnp
  set d := n.minFac
  have hd2 : 2 ≤ d := (Nat.minFac_prime (by omega)).two_le
  have hdsq : d * d ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hd16 : d < 16 := by nlinarith
  have hdiv : Nat.mod n d = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  have hc := hall d hd16
  rcases hc with (hc1 | hc2) | hc3
  · have : d < 2 := lt_of_blt_eq_true hc1; omega
  · have : n < d * d := lt_of_blt_eq_true hc2; omega
  · exact Nat.ne_of_beq_eq_false hc3 hdiv

private lemma smallPrime_all_ok :
    (List.range 54).all (fun i => isPrimeUnder256 (smallPrime i)) = true := rfl

private lemma smallPrime_spec {i : ℕ} (hi : i < 54) :
    (smallPrime i).Prime ∧ smallPrime i < 256 :=
  prime_of_isPrimeUnder256 (List.all_eq_true.mp smallPrime_all_ok i (List.mem_range.mpr hi))

private def checkEntry (A B A0 B0 d code : ℕ) : Bool :=
  let off := Nat.mod code 4096
  let c1 := Nat.div code 4096
  let bIdx := Nat.mod c1 16
  let c2 := Nat.div c1 16
  let q1Idx := Nat.mod c2 64
  let q2Idx := Nat.div c2 64
  let lo := Nat.div (Nat.add (Nat.add (Nat.mul (Nat.sub 64 d) A) (Nat.mul d B)) 63) 64
  let hi := Nat.add B0 (Nat.div (Nat.mul (Nat.sub B0 A0) d) 64)
  let p := Nat.add lo off
  let a := baseVal bIdx
  let q1 := smallPrime q1Idx
  let pm1 := Nat.sub p 1
  if Nat.ble 2 p && Nat.ble p hi && Nat.blt q1Idx 54 && Nat.beq (Nat.mod pm1 q1) 0 then
    let f1 := extractPow q1 pm1
    if Nat.beq q2Idx 54 then
      Nat.blt p (Nat.mul f1 f1) &&
      Nat.beq (geomSum q1 (powMod64 a (Nat.div pm1 q1) p) p) 0
    else
      let q2 := smallPrime q2Idx
      Nat.blt q2Idx 54 && !(Nat.beq q1 q2) && Nat.beq (Nat.mod pm1 q2) 0 &&
      let f := Nat.mul f1 (extractPow q2 pm1)
      Nat.blt p (Nat.mul f f) &&
      Nat.beq (geomSum q1 (powMod64 a (Nat.div pm1 q1) p) p) 0 &&
      Nat.beq (geomSum q2 (powMod64 a (Nat.div pm1 q2) p) p) 0
  else false

private lemma checkEntry_sound {g A B A0 B0 d code : ℕ}
    (hg : 63 ≤ g) (hd : d ≤ 64)
    (hA : g ^ 3089 ≤ A ^ 1768) (hB : (g + 64) ^ 3089 ≤ B ^ 1768)
    (hA0 : (g - 63) ^ 4941 ≤ A0 ^ 2828) (hB0 : B0 ^ 2828 ≤ (g + 1) ^ 4941)
    (hAB : A0 ≤ B0)
    (hchk : checkEntry A B A0 B0 d code = true) :
    ∃ p : ℕ, Nat.Prime p ∧ (g + d) ^ 3089 ≤ p ^ 1768 ∧ p ^ 2828 ≤ (g + d + 1) ^ 4941 := by
  unfold checkEntry at hchk
  dsimp only at hchk
  set off := Nat.mod code 4096
  set c1 := Nat.div code 4096
  set bIdx := Nat.mod c1 16
  set c2 := Nat.div c1 16
  set q1Idx := Nat.mod c2 64
  set q2Idx := Nat.div c2 64
  set lo := Nat.div (Nat.add (Nat.add (Nat.mul (Nat.sub 64 d) A) (Nat.mul d B)) 63) 64
  set hi := Nat.add B0 (Nat.div (Nat.mul (Nat.sub B0 A0) d) 64)
  set p := Nat.add lo off
  set a := baseVal bIdx
  set q1 := smallPrime q1Idx
  set pm1 := Nat.sub p 1
  split_ifs at hchk with hcond hq2
  · simp only [Bool.and_eq_true] at hcond hchk
    obtain ⟨⟨⟨h2p, hphi⟩, hq1lt⟩, hq1d⟩ := hcond
    have hp2 : 2 ≤ p := Nat.le_of_ble_eq_true h2p
    have hphi' : p ≤ B0 + ((B0 - A0) * d) / 64 := Nat.le_of_ble_eq_true hphi
    have hq1_lt54 : q1Idx < 54 := lt_of_blt_eq_true hq1lt
    obtain ⟨hq1_prime, hq1_256⟩ := smallPrime_spec hq1_lt54
    have hq1d' : Nat.mod (p - 1) q1 = 0 := Nat.eq_of_beq_eq_true hq1d
    obtain ⟨hFb, hgsb⟩ := hchk
    have hF : p < extractPow q1 (p - 1) * extractPow q1 (p - 1) := lt_of_blt_eq_true hFb
    have hgs : geomSum q1 (powMod64 a ((p - 1) / q1) p) p = 0 := Nat.eq_of_beq_eq_true hgsb
    have hprime : Nat.Prime p := prime_of_cyclotomic_one (by omega) hq1_prime hq1_256 hq1d' hF hgs
    have hlo_le : ((64 - d) * A + d * B + 63) / 64 ≤ p := Nat.le_add_right lo off
    have hlow : (g + d) ^ 3089 ≤ p ^ 1768 := lower_bound_secant hd hA hB hlo_le
    have hhigh : p ^ 2828 ≤ (g + d + 1) ^ 4941 := by
      have hm1 : g - 63 + 64 = g + 1 := by omega
      have hB0' : B0 ^ 2828 ≤ (g - 63 + 64) ^ 4941 := by rw [hm1]; exact hB0
      have h0 := upper_bound_chord hA0 hB0' hAB hphi'
      have hm2 : g - 63 + 64 + d = g + d + 1 := by omega
      rwa [hm2] at h0
    exact ⟨p, hprime, hlow, hhigh⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond hchk
    obtain ⟨⟨⟨h2p, hphi⟩, hq1lt⟩, hq1d⟩ := hcond
    have hp2 : 2 ≤ p := Nat.le_of_ble_eq_true h2p
    have hphi' : p ≤ B0 + ((B0 - A0) * d) / 64 := Nat.le_of_ble_eq_true hphi
    have hq1_lt54 : q1Idx < 54 := lt_of_blt_eq_true hq1lt
    obtain ⟨hq1_prime, hq1_256⟩ := smallPrime_spec hq1_lt54
    have hq1d' : Nat.mod (p - 1) q1 = 0 := Nat.eq_of_beq_eq_true hq1d
    obtain ⟨⟨⟨hq2lt, hneb⟩, hq2d⟩, ⟨⟨hFb, hgs1b⟩, hgs2b⟩⟩ := hchk
    have hq2_lt54 : q2Idx < 54 := lt_of_blt_eq_true hq2lt
    obtain ⟨hq2_prime, hq2_256⟩ := smallPrime_spec hq2_lt54
    have hne : q1 ≠ smallPrime q2Idx := Nat.ne_of_beq_eq_false hneb
    have hq2d' : Nat.mod (p - 1) (smallPrime q2Idx) = 0 := Nat.eq_of_beq_eq_true hq2d
    have hF : p < (extractPow q1 (p - 1) * extractPow (smallPrime q2Idx) (p - 1)) *
                  (extractPow q1 (p - 1) * extractPow (smallPrime q2Idx) (p - 1)) :=
      lt_of_blt_eq_true hFb
    have hgs1 : geomSum q1 (powMod64 a ((p - 1) / q1) p) p = 0 := Nat.eq_of_beq_eq_true hgs1b
    have hgs2 : geomSum (smallPrime q2Idx) (powMod64 a ((p - 1) / smallPrime q2Idx) p) p = 0 :=
      Nat.eq_of_beq_eq_true hgs2b
    have hprime : Nat.Prime p :=
      prime_of_cyclotomic_two (by omega) hq1_prime hq1_256 hq2_prime hq2_256 hne hq1d' hq2d' hF hgs1 hgs2
    have hlo_le : ((64 - d) * A + d * B + 63) / 64 ≤ p := Nat.le_add_right lo off
    have hlow : (g + d) ^ 3089 ≤ p ^ 1768 := lower_bound_secant hd hA hB hlo_le
    have hhigh : p ^ 2828 ≤ (g + d + 1) ^ 4941 := by
      have hm1 : g - 63 + 64 = g + 1 := by omega
      have hB0' : B0 ^ 2828 ≤ (g - 63 + 64) ^ 4941 := by rw [hm1]; exact hB0
      have h0 := upper_bound_chord hA0 hB0' hAB hphi'
      have hm2 : g - 63 + 64 + d = g + d + 1 := by omega
      rwa [hm2] at h0
    exact ⟨p, hprime, hlow, hhigh⟩

private def checkBlockAux (A B A0 B0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, d, packed =>
    let code := Nat.mod packed 268435456
    checkEntry A B A0 B0 d code &&
    checkBlockAux A B A0 B0 k (Nat.add d 1) (Nat.div packed 268435456)

private lemma checkBlockAux_sound {g A B A0 B0 : ℕ}
    (hg : 63 ≤ g)
    (hA : g ^ 3089 ≤ A ^ 1768) (hB : (g + 64) ^ 3089 ≤ B ^ 1768)
    (hA0 : (g - 63) ^ 4941 ≤ A0 ^ 2828) (hB0 : B0 ^ 2828 ≤ (g + 1) ^ 4941)
    (hAB : A0 ≤ B0) :
    ∀ (k d packed : ℕ), d + k ≤ 64 →
    checkBlockAux A B A0 B0 k d packed = true →
    ∀ j < k, ∃ p : ℕ, Nat.Prime p ∧
      (g + (d + j)) ^ 3089 ≤ p ^ 1768 ∧ p ^ 2828 ≤ (g + (d + j) + 1) ^ 4941 := by
  intro k
  induction k with
  | zero =>
    intro d packed _ _ j hj
    omega
  | succ k ih =>
    intro d packed hdk hchk j hj
    unfold checkBlockAux at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨he, hrest⟩ := hchk
    cases j with
    | zero =>
      simpa using checkEntry_sound hg (by omega) hA hB hA0 hB0 hAB he
    | succ j' =>
      have hrec := ih (d + 1) (Nat.div packed 268435456) (by omega) hrest j' (by omega)
      have hidx : d + 1 + j' = d + (j' + 1) := by omega
      rwa [hidx] at hrec

private def checkLoAnchors (g : ℕ) : List ℕ → Bool
  | [] => true
  | A :: rest => Nat.ble (fastPow g 3089) (fastPow A 1768) && checkLoAnchors (Nat.add g 64) rest

private def checkHiAnchors (m : ℕ) : List ℕ → Bool
  | [] => true
  | [h] => Nat.ble (fastPow h 2828) (fastPow m 4941)
  | h :: h1 :: rest =>
    let mp := fastPow m 4941
    Nat.ble (fastPow h 2828) mp &&
    Nat.ble mp (fastPow (Nat.add h 1) 2828) &&
    Nat.ble (Nat.add h 1) h1 &&
    checkHiAnchors (Nat.add m 64) (h1 :: rest)

private lemma checkHiAnchors_head_le {m h : ℕ} {rest : List ℕ}
    (hchk : checkHiAnchors m (h :: rest) = true) : h ^ 2828 ≤ m ^ 4941 := by
  cases rest with
  | nil =>
    unfold checkHiAnchors at hchk
    have hle := Nat.le_of_ble_eq_true hchk
    rwa [fastPow_eq h 2828 (by decide), fastPow_eq m 4941 (by decide)] at hle
  | cons h1 rest' =>
    unfold checkHiAnchors at hchk
    simp only [Bool.and_eq_true] at hchk
    have hle := Nat.le_of_ble_eq_true hchk.1.1.1
    rwa [fastPow_eq h 2828 (by decide), fastPow_eq m 4941 (by decide)] at hle

private def checkChunkBlocks : List ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | A :: B :: _, hA :: hB :: _, [(cnt, packed)] =>
    Nat.ble cnt 64 && checkBlockAux A B (Nat.add hA 1) hB cnt 0 packed
  | A :: B :: loRest, hA :: hB :: hiRest, (cnt, packed) :: b1 :: blkRest =>
    Nat.beq cnt 64 &&
    checkBlockAux A B (Nat.add hA 1) hB 64 0 packed &&
    checkChunkBlocks (B :: loRest) (hB :: hiRest) (b1 :: blkRest)
  | _, _, [] => true
  | _, _, _ => false

private def chunkSpan : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (cnt, _) :: rest => cnt + chunkSpan rest

private lemma checkChunk_sound :
    ∀ (blkL : List (ℕ × ℕ)) (loL hiL : List ℕ) (g : ℕ),
    63 ≤ g →
    checkLoAnchors g loL = true →
    checkHiAnchors (g - 63) hiL = true →
    checkChunkBlocks loL hiL blkL = true →
    ∀ n, g ≤ n → n < g + chunkSpan blkL →
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 3089 ≤ p ^ 1768 ∧ p ^ 2828 ≤ (n + 1) ^ 4941 := by
  intro blkL
  induction blkL with
  | nil =>
    intro loL hiL g _ _ _ _ n hn1 hn2
    simp [chunkSpan] at hn2
    omega
  | cons hd tl ih =>
    rcases hd with ⟨cnt, packed⟩
    intro loL hiL g hg hlo hhi hblk n hn1 hn2
    cases tl with
    | nil =>
      cases loL with
      | nil => simp [checkChunkBlocks] at hblk
      | cons A loR =>
        cases loR with
        | nil => simp [checkChunkBlocks] at hblk
        | cons B loR2 =>
          cases hiL with
          | nil => simp [checkChunkBlocks] at hblk
          | cons uA hiR =>
            cases hiR with
            | nil => simp [checkChunkBlocks] at hblk
            | cons uB hiR2 =>
              unfold checkChunkBlocks at hblk
              simp only [Bool.and_eq_true] at hblk
              obtain ⟨hcntb, hba⟩ := hblk
              have hcnt : cnt ≤ 64 := Nat.le_of_ble_eq_true hcntb
              unfold checkLoAnchors at hlo
              simp only [Bool.and_eq_true] at hlo
              have hA : g ^ 3089 ≤ A ^ 1768 := by
                have h := Nat.le_of_ble_eq_true hlo.1
                rwa [fastPow_eq g 3089 (by decide), fastPow_eq A 1768 (by decide)] at h
              have hlo2 := hlo.2
              unfold checkLoAnchors at hlo2
              simp only [Bool.and_eq_true] at hlo2
              have hB : (g + 64) ^ 3089 ≤ B ^ 1768 := by
                have h := Nat.le_of_ble_eq_true hlo2.1
                rwa [nat_add_eq, fastPow_eq (g + 64) 3089 (by decide), fastPow_eq B 1768 (by decide)] at h
              unfold checkHiAnchors at hhi
              simp only [Bool.and_eq_true] at hhi
              have hA0 : (g - 63) ^ 4941 ≤ (uA + 1) ^ 2828 := by
                have h := Nat.le_of_ble_eq_true hhi.1.1.2
                rwa [nat_add_eq, fastPow_eq (g - 63) 4941 (by decide), fastPow_eq (uA + 1) 2828 (by decide)] at h
              have hAB : uA + 1 ≤ uB := Nat.le_of_ble_eq_true hhi.1.2
              have hB0 : uB ^ 2828 ≤ (g + 1) ^ 4941 := by
                have h := checkHiAnchors_head_le hhi.2
                have hm : g - 63 + 64 = g + 1 := by omega
                rw [nat_add_eq, hm] at h; exact h
              simp [chunkSpan] at hn2
              have hres := checkBlockAux_sound hg hA hB hA0 hB0 hAB cnt 0 packed (by omega) hba (n - g) (by omega)
              have hn_eq : g + (0 + (n - g)) = n := by omega
              rwa [hn_eq] at hres
    | cons b1 tl' =>
      cases loL with
      | nil => simp [checkChunkBlocks] at hblk
      | cons A loR =>
        cases loR with
        | nil => simp [checkChunkBlocks] at hblk
        | cons B loR2 =>
          cases hiL with
          | nil => simp [checkChunkBlocks] at hblk
          | cons uA hiR =>
            cases hiR with
            | nil => simp [checkChunkBlocks] at hblk
            | cons uB hiR2 =>
              unfold checkChunkBlocks at hblk
              simp only [Bool.and_eq_true] at hblk
              obtain ⟨⟨hcntb, hba⟩, hblk_rest⟩ := hblk
              have hcnt : cnt = 64 := Nat.eq_of_beq_eq_true hcntb
              subst hcnt
              unfold checkLoAnchors at hlo
              simp only [Bool.and_eq_true] at hlo
              have hA : g ^ 3089 ≤ A ^ 1768 := by
                have h := Nat.le_of_ble_eq_true hlo.1
                rwa [fastPow_eq g 3089 (by decide), fastPow_eq A 1768 (by decide)] at h
              have hlo_rest : checkLoAnchors (g + 64) (B :: loR2) = true := hlo.2
              have hB : (g + 64) ^ 3089 ≤ B ^ 1768 := by
                have hlo2 := hlo_rest
                unfold checkLoAnchors at hlo2
                simp only [Bool.and_eq_true] at hlo2
                have h := Nat.le_of_ble_eq_true hlo2.1
                rwa [fastPow_eq (g + 64) 3089 (by decide), fastPow_eq B 1768 (by decide)] at h
              unfold checkHiAnchors at hhi
              simp only [Bool.and_eq_true] at hhi
              have hA0 : (g - 63) ^ 4941 ≤ (uA + 1) ^ 2828 := by
                have h := Nat.le_of_ble_eq_true hhi.1.1.2
                rwa [nat_add_eq, fastPow_eq (g - 63) 4941 (by decide), fastPow_eq (uA + 1) 2828 (by decide)] at h
              have hAB : uA + 1 ≤ uB := Nat.le_of_ble_eq_true hhi.1.2
              have hhi_rest : checkHiAnchors (g + 64 - 63) (uB :: hiR2) = true := by
                have hm : g - 63 + 64 = g + 64 - 63 := (Nat.sub_add_comm hg).symm
                simpa [nat_add_eq, hm] using hhi.2
              have hB0 : uB ^ 2828 ≤ (g + 1) ^ 4941 := by
                have h := checkHiAnchors_head_le hhi.2
                have hm : g - 63 + 64 = g + 1 := by omega
                rw [nat_add_eq, hm] at h; exact h
              by_cases hlt : n < g + 64
              · have hres := checkBlockAux_sound hg hA hB hA0 hB0 hAB 64 0 packed (by decide) hba (n - g) (by omega)
                have hn_eq : g + (0 + (n - g)) = n := by omega
                rwa [hn_eq] at hres
              · change n < g + (64 + chunkSpan (b1 :: tl')) at hn2
                exact ih (B :: loR2) (uB :: hiR2) (g + 64) (by omega) hlo_rest hhi_rest hblk_rest n (by omega) (by omega)

/-! ### Part 5: Chunk certificate data and kernel verification -/

private def loChunk0 : List ℕ := [16045864, 16180960, 16316541, 16452605, 16589151, 16726180, 16863691, 17001683, 17140156, 17279109, 17418541, 17558452, 17698842, 17839709, 17981054]
private def hiChunk0 : List ℕ := [15913230, 16047848, 16182951, 16318538, 16454608, 16591161, 16728197, 16865714, 17003713, 17142192, 17281151, 17420590, 17560507, 17700903, 17841777]
private def blkChunk0 : List (ℕ × ℕ) := [
  (64, 281889395116594802386243895356587313251419990195853004991652082630034983424636284339778893844270456051755453758004990649139086998979786605880676481070605300371711043327287707951389351271722528531451498326201074024499440763423930588978214397389959876480083563042030259815768276469357085199122873910200159906278445260535376919789420468430928840033797863790729303855892239523232387632824796825710596238838427403630705125217381431983697679011867827353413889902550784102534297381275144835355452154883293387570790034613142511897668463653568729),
  (64, 238280756051239174426421206531464901815702381249113737886495934998798434528437795965977474085249824873121724620973577437191830035105443819688178811215594937146314549563298885456975496528055964960228230912110570056359110517126590602268169398358708321163363494424327526461802041455555349026584599820219503987280734719940396349676293256463291173120030673978839700471729472885416505058464381497565835307302468015644436335730464738934669407328962778495608023864395498971375554897779147179399867536635677995609377702565690457969073068310143369867),
  (64, 235827876907858476186748666739028573077332054921086010375735599083694720148872583914090859063780128203815952361773642243654039726545012498797753815317241534761193714650334196418939750635111954696567578308344579127169249383803829321890120397799761900846225993746505549177226237893223741658655121540607975345912229758761513220099802194570580041721629161047726049033472482950175385206082342095761954682612604665871884497296014738777363538147717455943815245533966140656293941097801629363069834194624497967078105760915768925038177518675719893380),
  (64, 43677424552097649531355277444651880419507796403311512615279613769363214122959616376390067674111257077656567062605598744980262494792608975893581177764730486289334280090308393074188429331824833705491527618856138462130313944074648203711235762048548976615835077130801511470320019210849149762712207764213490933963148540708990326842872210272617537527820069036207004850991326055735582719058141040877652909530523841949746064761214676215581030415016316033785566441344661595678695945787301310288863064468001118076850163953829984496538135204654157862),
  (64, 238213456930575481171355825030418488629462624201229851731028075235918443856735739462780685029872842262039607192603886275760301358957670523255073966982225566248847706296432491876352743291365401266993083072764481253163127814137860933048267092294477414568430914909967929919183354544460330718317798849284705480882992920259704567905084811040073808678414558521597139923750738502405380994295208637685685434972022662485462489680665994410974089440220869855409063001612820062134068805633161990593658993256408702145593740089828616263659353583321683352),
  (64, 61257536580267263278346858429702079464493894429910766627099184811385032491340188637548889542279166215685287530242747991058821960900219072305336246769625562121690492694128450040107649139300670766088932759456012469422283747325609868580435980000280805056982128008342512149024675402471390067924479545750500483124811291217637384769725399004567572604384929522587472060828584353052509229472846258129450117702365948536602476646463699181548960152600790895885426253252006098414497592768122171605675114143023003923443607551381680090366172125194237725),
  (64, 238144052866637534008869784894349847953724291422401355431238732443821928850569533543364056606188064856651685106849879813358039774156143504828008753874963117411155520767312212278987392410929941989176961156527358756643091357002173532152951172353098726666001402032871892162929758267568691727104689206635534202481605057811456194988497315700400701460435464292836691775888390009215170014209956529595426443402108211859020237455180928762622098671666267409138692730520818797413302058858466773954326990488821142101380160613014723846009423366309025632),
  (64, 236782595025387374305405540329489029752353610125242771190723900529231764569333639358776018256276845845140075233026385845573782130356564042848305481577789623147875118384223634963735206481588636686189128303357660942509650519663776240837186706592854734791509070937449463566481952740359262120378668907444068382375424689616240901368841891984954085908634066003593508072190607188681645734032831073244230811492291349375806740258470840566169521309396739280045317700914184070585477589201782325076164718572768004642265542203117866437595191722245161758),
  (64, 236986248494117720582639999390733453513218395983481551104411184179113595925963124678222102060992565623474756865582318874366237146759777120573134102042697699212575044820073752412409252423553612495279818333972463512735636826398174559636557316892998840231802443116322245256093421275417740854008646367330050738082626480394015718424726415048021393520723107257285056655818579115442882469700786365004525464324064059435862576203275409094741909611763209888881924514060429045630681838759953410799777953415503584370200024386605331743515259323084837105),
  (64, 236713989550586002297430127202492071911400423903797455606365282147381210918951901955012093412192839821970238618046760991283643313476021086083374228923096591776549741058299460640954127398350706739985637766705099797804975958359278801116369679541861182903430824936927049977702174032650998959394546920888833808108445914999966632453171672191786462711037427674062690874642243823395848915366418523987289341424738381594026689678457258458876434694353020518146444144301979205900371653108633550227701557757110484120229662556426596538749996664825775662),
  (64, 119788155887379634666106993850533375220605590938763600626498916746782707879694912436843714019281877866441830505533632051845109608357189400604545700690178161026856119828901439992572998526946696729085429843523035126652331579399801416080227906560362887544992882635075887358309736608262609242164009797845126329258709123634446935101353793939905993201487748273120930556135674718855410233332727404410248472368977482876478299966160588677148531664635473222434788629762173088428513897575308628809393557548602196106791645306541760252344771088563569360),
  (64, 281412152330369986078009845813270175124497486796565256601153950644696405927430333622978438191859251828097789075238677757503918999387264077271903738558039139042353271609488439433101379629151368953716623535789435739330752089118172874968385418751369425037854368975699846853103505837067881435742290380503685074436383355361258181441892303511738680585182666656067690149955295746558664097708132493565590980398269455654965856575520858330775111114433735136236923858825463490133156881052058325963780977178897447410939749289263478898688331073651277),
  (64, 4633741247769828117945498229623209615166843642843853114711479156364404293095315311732951482214910414675196828391021300995772843018162436154984384404556837452200394689275896401444791100808799218691257339750248553814546519082663057848519180993185628379514556840519779032782330655950601607763779471079681925871792332638884886998736315405155598855053017546577096304199743686621286784702981468215683906811664299322134621187429858271560589466591446855672115158034026724626153567560188787858118468398694760310322021846798369373029242701551567483),
  (64, 77915078995788661880232034408942899812022623205127805506119407280890832656265543301808389089962675682069758939461943144305757692033737657008798990057296585217749811983088575752980604849415338338891018522324557838934648219856762383371173080191774195306369242675325145486142681175432459100045539625312897134131262291610230565402367314341036198899502678109508574335834822465253837470000898338684713630473044107182906628853968557853117337236200692088871303095891030723285571191613202235514662610730599126648543579678584751462736090117703416)
]
private theorem h_lo_0 : checkLoAnchors 13305 loChunk0 = true := rfl
private theorem h_hi_0 : checkHiAnchors 13242 hiChunk0 = true := rfl
private theorem h_blk_0 : checkChunkBlocks loChunk0 hiChunk0 blkChunk0 = true := rfl
private theorem h_span_0 : chunkSpan blkChunk0 = 896 := rfl

private def loChunk1 : List ℕ := [17981054, 18122876, 18265174, 18407947, 18551195, 18694919, 18839116, 18983787, 19128930, 19274547, 19420635, 19567195, 19714225, 19861727, 20009698]
private def hiChunk1 : List ℕ := [17841777, 17983128, 18124956, 18267260, 18410040, 18553294, 18697024, 18841227, 18985904, 19131054, 19276677, 19422771, 19569337, 19716374, 19863881]
private def blkChunk1 : List (ℕ × ℕ) := [
  (64, 345155598247884421339919316700985257876285288116873680458687829173849281028094798047110058544949393884120509014346784924023961401646683493135147945790201545605337486353374466734816412800045021512484314434448294721903602711677736987139981496551785967954308619837182979583245032096473340170190745600162820176448562034168106122792215035647987329361696936892711794488785248839271362661556510640406726576919588710612989230815713610628384851057964324699754750048890390861429399919747330116756749158995214709879272831044468768274726691631793901),
  (64, 85467149629805778707997205489711056665881776454369750271324901375148374973111740275275902141553737730149878967846472739137482060828452943873110440300307038840587501695657210861577152466393350293834311664253175377498184861031239893620796970571162655012046465979136038990037738362387618009379028744384871125634454836759134949026107572945173031319501072989373679516453422993448851826573740539394407261317712292880259380667421418437012141935973517473413753663887244643175996297986520359673177942006860186032948180353645963876463452249658757),
  (64, 8791455706468852380938840243767850894565665759562991116149146169299062817952032214132631656007035795591863311015368381699432364069850874284481836988271534635917747488250465036988858260315789810872459982808472904033949996964873446555310639282915946776988399073342340668446382211952032810069573857641618874189307649980239654567684910906770932331092403989051954495909531937772628138171075497520347549025423632699376045018140800095020378233043173614776443231539061846276013412954245214850859336365158919152723534977320441838202787345899589959),
  (64, 214149149183430999068568489974050845964583774826801076509562977802734194453235685184917654829408164130952980315804076290872775471511864447817459435941397957653645692931724538909798039737394449665712698512320977390765750432814790795517281551706679648878992558909121429922960275252660018198533255281407512911546941986018203321888500294166113730993849342088694486933417077485023160176049403962908800866567978424170341236310147120614544480835312795341902506835032341901507614400235444561515651842728367750722367166078873886188754848228454454),
  (64, 236850786733116339822355312821355399920037967167863465933608529674094294100491837932476426888704411750487786609600039085010666313122206526470402808720245627088826743778415518796608574600243849037735192342149766967992219954438747884609734071335635506743685927595066476992957561378642181550811223679357402665054314231045527448166637051773168644420963332007397434919495403511617950862641632568111175215564679535570311568953054771512016414569196847459327025953378162230926678400874363463294039777070227041864858520573043352177513333521996518870),
  (64, 18125515332911169306952568339411618579895372465927472515718113627936405703905359126565131972941584047760537875729924367754502145730494842269280037901356664185879378746625439846384553402655091015054089997759874447388517379389466903771894715686873377379667500272375841367810078327659691881003474798224070714810427787607810147119482199690104473752043733378424653740582082790984738429695946459980702846384442882602232760130969627218308047566459436357476001131585205990518656327261339717846224362944604515766590897925926999538985174325516305418),
  (64, 236849656310791952288957369289252726929345031072623775395500000636149526310213450998380540918556734574404925780197114045522264182501984152697151142173292149373989262947771321821655783821113049318903457676480298795652030969736680705096872063116332211701213515115838935721392754961631760318730164322054744904570213226080281623153841286740373838053470173612633472978736630927959221392734316721167913810528383820880441724225087902083931869445898456100737565831749178226538584836360046459205224512196736838727970608046891482270495388645760194549),
  (64, 237463868133835899070644227709909774048740136955880104785424610698215391178193084327868296562082078966803456300912483554662443189137188953635146403886798681739150220991290503511948903216750031886517143786026870388257236651859869912158814543492280693782171085537916220368186024053679679397640928817376354887409699360110443072030994009728920807846673971013511023071002033468431213493669662536827399046156300197373570588302930321307349168929344481391484479640430174331889744586751858770295603633720032880348424339601685758617554227391044583746),
  (64, 87491164483213847573141943432453109066844577599406198016199647994237352256226588968912713946033001064635280415790887890911911778816900533024844537104952420679007953519497514365043602108305234837341429269911929936842272403384734336163768659702998017116605929215778787996118241120921603736150302832139755376437284813393163443202739357364932379983184674814961431414658415309327100347191917167354388883270644451334951683076523530435272226252936217489780393744705883505966041215120626058220968110154353090681102634394606770847175857731726017263),
  (64, 237531657253770985609200489348703474870318939313645793278029137023871057310111563011749585935370209567659932713962850377326519239406130126601335397631807282669390561364728024649691892163197186877203117608680311100555599091993890219217101289487331576442432338255644859649624044997129023779162321844885655940023506086515172560549504753679856059484366910068411391380898688371182525324202101761262123030358958503676999619179318704707089300968407291789458022635423231307710055185541139960181889789761184372894694345231827606932740274383816296072),
  (64, 74204292185491697856842173749318838248215342963157615817507218367812078269124285899846692630821331074149477866734653200002222639560574649890813901461933075730238517952804703405337307100606128586410723632799998977554764870964479657050502749698086446321607234172505126700082105049793710215198020401648813524396070804084973628932992682702990138299950970560512351389093937162264796480403509379817814024195956534613647504912831233904501246537348025806522223425465545260653113868735149159959195402518483716926706421934087119128832958092098601466),
  (64, 618662827980126626624977666333760759127421239225363008472214422663648116265887506154962034227814820653416803518867121332651205308026525216602311229244852759205123589154988588148801175662716163010997931707148773436534123788634192931500832683155930412252532084173629725667709143624664142234363774961056600907596315142460457190982488917557221285302788801091002728476928483391803746631207496724328454690549352898669948421972047279087880473784668319449350733763974970995487699527914630263455964179939612914238580369276689720050708578015840176),
  (64, 4387513232034873542074645494047303096838518986493175220593282615558441254227548053931088547444960263120816774142834149966101761422073889458244891166968827732640608903214359073165236747745985153329769907051557233328320400531761756246780047161752619222248512048325805105845189109855103525673348205509522959185685698573572550400704295456093694400058442332207026718713773410634130480224081436606726772684671357053700239058245958254253096048856289254280065365133957690109630511490650443564230183584948442099070169085275692382501039964352960336),
  (64, 237054788149353625680619749900115322745315765815566048388707262854822072967031191009903027293779388060837157362466058282665653450789371627450411525690999328998824267841082484755386256176945897117344411409620253777738941944362747199423370113442590004269761288615136127381142324618263748396154056330803794841156941738163675392382187820750010571604048160565449878667292383824097510288342106053713855955373709415846891156035844377176885740939348976975758683673726491963849418708903545578905878670228051699340474786230477871638038399914565961656)
]
private theorem h_lo_1 : checkLoAnchors 14201 loChunk1 = true := rfl
private theorem h_hi_1 : checkHiAnchors 14138 hiChunk1 = true := rfl
private theorem h_blk_1 : checkChunkBlocks loChunk1 hiChunk1 blkChunk1 = true := rfl
private theorem h_span_1 : chunkSpan blkChunk1 = 896 := rfl

private def loChunk2 : List ℕ := [20009698, 20158138, 20307048, 20456426, 20606271, 20756585, 20907365, 21058612, 21210324, 21362502, 21515146, 21668253, 21821825, 21975860, 22130359]
private def hiChunk2 : List ℕ := [19863881, 20011858, 20160305, 20309221, 20458605, 20608457, 20758776, 20909562, 21060815, 21212534, 21364718, 21517367, 21670481, 21824058, 21978100]
private def blkChunk2 : List (ℕ × ℕ) := [
  (64, 61530041790457021216540961265856712388825229049271037650092372858790794043875528044864434766903715280970823033604538421889829549028333820202894640075843433182460521083404576723155297840547672079133738049233903317302282332643161948111782561948960314611087816936441593398564493082518501792737498669068285889474408403532867616505172957302808004629951381855765102406809661992995663346626923279957824811182801744207151367428346125697806225720740455582456787786594793620388990743609535221826317486047216820288601797318716060853390137685438693617),
  (64, 8735744811632661430214998085999946306444977862522199524413074242034374574026802815227784088790893326337926544294069902863615491900075127949341903074833141337564170510508777860084379906390380925588246546867064613248196631837507753836191302079740316228651606470845290630334921733337723722706450130708257976146465534873070719472513351076486055636661650335997285741841551165041183384340382792047046278903441944640954215448975966871186203711655802185285285562302548683508344128002930096066010856063252167122577801983137879652013907599182423879),
  (64, 13356135142029517168614951309491132759062066944396808435519250978449834230405120887960089477879204613035733319654428555867931168686113085976036360110408046578036578552499070533260147264371194285594246850149878043070549278054508635380392375803505016125198992595560948752357331561222949740451042833277938327501986793711036821110328462397588519167529850353924156601205053158985418259970248019755407409088763279162998368189218535340665617867283234251848292161629406162868500017834030945142372970864144840686010339006001853744734270344453433241),
  (64, 77204573054461724766202669089742831456274195534549597152031989275618913500373118674302398407205627647930423505894965948915908606054520973092581421594632007257413643768919537223061685424686832400009194050705437646495222749245578536946410579252772047462076164087398784403841716061067170870136551909799228796001295352286737789997207458471251907067751383900678593760633410644802200892332461449675372670312714993122242091927381942059710706961394358546861815519878449880654897350266621251797736759615744827829880641923659762520911659720381723),
  (64, 158364548343446940093050299922995147795431531824472866463957486747262712577664283453022023357969916959292023080832241947266854513447574045408045912176232751435507793310697139644466461996046166912663564349579621016626567995120736167980287027788767666572858484780095304862264424279150447682449891037226719399265538150760768956243151329877494055647896862204675728257871944512246226917558358234285241825527169865899487039140225106210571560460289532393565204651401180351178080262903585229360135422560518340089705646308441828192090999373177538),
  (64, 235964742064134625022685187196723394765626780590212812260056716508890883234089373631565084742126274980967375383378277331926140312601546231408942182017993565026052943221025983107747074200212680255597601705976849684109049731109563366969328104596532891785261591782500971462945673264319288033716197666352412996235953978833490626333777092082175811795716774776387909141280860776767347214759593256831290225443374604122879777174810454052223412330664369920193982091705827507577372864119961356345006023949662708800877214205110797560645985266018095776),
  (64, 235964386712678041581847275162189135997363390249619415336632595724235357109505785727421795979407838859910206473970375477895341203147518647781309028187201624391614981931163847892238463121277579725924080494443881020836123086724241769734931183783627022222462093178653401647746459810810014335007777247709964524360257777785283325276376444109265397519319251496156428801795040489092295290545293473117389508181818707456367932499913576598680638415500845618642350686588965704555083627756057072275099051769990755894234907389725330033905322690890825880),
  (64, 30663133394182745134818509128335571446521762696328588782443902632978578512991993286683727955668168317937432727217839715421057964903408712724053918530185380030596400474058792485021279323152649651924485883499388582057258051400992061079653852382502568478336070282469640422025288055721185664783165126128605899595688077993247704755891999422853516595300661076115159834421143339405144040483782773492705838100396725421912683607165182097477819638513601881479381651084705630319621792596070598570000368012688203740639582509026061741821408715704895037),
  (64, 238009029840194206982812797703596709840037056309076616197675306728991671416496208662489584046336233076724200944499638923071211208943355238016489472223502162226246340065589916630211215057709642778310043512716406579459850888720908496638217296662165965765779169683259533666418387092441588964875747656459158230809688076065896115089903275464122911711058199630110897769699872822810787689470851310261378820296739892200727791119591993018583031199305299488198398038822781465379639621053973769213504210167638612076248444226603590390515650286814627969),
  (64, 17452036694796357968625680412349138861355674572357466753498319686535202540621404679429359985364036944802547590534048511086208026297152738783894036995519941029751570091803283059278798871126687978919471782704696640277202061035058338026426611004201368177415575016156885269588052654386370466936151040574344607896995556265460600084322992347077092171821187333260098596114174877886063634316641413581806003423339299240055496123448179090128497898838395115619889554655402869976901378171381978417617466514526635453785911550542662409759175152410781245),
  (64, 4370372795780956252455750506721546972705578194906175518177807746134268135014866673088904421137474572322786305670123210862365207782878003028359526089326549382620562731732800220047672032081537460575236509246886408006233456088867644556535872486519979168034825552197710324004344621722957195587974656741181135718058130708473036770472322244535057220086504705928094598218026540865657158919258367925182194795558259950547882456635969918793124336271770930646038444478635890630192848499612278954535982235225716172857907652261657397946784250941482007),
  (64, 13160282212090881938510615096998244797877605491849204977564874121785373487873297615775815987766830136269948815276101240399451346825337244962599625592932117076295473818902329823305643565711940739110304501065558626141713887531461686011945270462604869477166164153404948371009399826696000313444740214488486108804892890868912233886430889519829822725030159127862680630492549800035763207306454922303880654532798187263580594188821442821351448658446318133521057603498513875195925924057842555513927656744035784096967175512819782940929198354847760812),
  (64, 57509458005622281968108804482391355859929621782163721878049495852674362164995929272982683453499206652413171713491085476653257719831760551426374401575814838979265151459282007399080146946861800458034226317203392849322410043043301323495558866023416589434262004788137955757627270751458996551038751155506757300147554829086088234519813409241953335285316627371201995492267467105054107736008449018455241294339251534959509275110515112141381712300895167682258491955708513313999162326197794950627431223262948627712839431752274195191389400691229726394),
  (64, 237531740425518052640648441913315231078134719171154978977589725180874644061724526972958706666114143816356392845339365553068610887993686140723778047062406813539894752220145471852422919554541283963246513777381555800859415814992966793135886632091501288355078564436120752349798689512565354967484244092981946811231284636013375372789356235882561768501349691368637956176440029002514186437941618993006332631010729481157687596402983564461587545540936820469443250763905117520335586447182655605972766352459808392098423390720111045865091181799270711673)
]
private theorem h_lo_2 : checkLoAnchors 15097 loChunk2 = true := rfl
private theorem h_hi_2 : checkHiAnchors 15034 hiChunk2 = true := rfl
private theorem h_blk_2 : checkChunkBlocks loChunk2 hiChunk2 blkChunk2 = true := rfl
private theorem h_span_2 : chunkSpan blkChunk2 = 896 := rfl

private def loChunk3 : List ℕ := [22130359, 22285320, 22440743, 22596628, 22752975, 22909782, 23067049, 23224776, 23382963, 23541608, 23700713, 23860275, 24020295, 24180772, 24341705]
private def hiChunk3 : List ℕ := [21978100, 22132604, 22287571, 22443001, 22598891, 22755244, 22912057, 23069330, 23227063, 23385255, 23543907, 23703017, 23862585, 24022611, 24183093]
private def blkChunk3 : List (ℕ × ℕ) := [
  (64, 52467237127885827559472634725274131039221545569019397475135734129216354558582824624948569525448724970783803760672351333317802861673016252000198617267245250559453628238864960423373677002187081333615166813646960121472034371977230944904181339184337612518356381743282351578383197955464676714047324150512896582743733650184282022933511591666978582872382915805414443240292814440766914993961567843370945656121326537342028217948886458218557872255245617166851398111964903472135993626796030648522851514521726273409870268854957824660278424232982282468),
  (64, 48447945016312228767758474921169049953317601268984037870372086361283102121189191696157703518865143248244600312622834210379254908832583301866720620467795525630723985031799948091589088400516340861874166424797836369166767620931597336177904780555076783240856699230777496146602677835379567278523638907896497257924405315596690824414122207689002918062890274893428388433843101849901332654841183842747417019254085911153633115285544954518705631888521929779502691178393613992027291964104862323146900753940601115912970947835876857511183814894016331987),
  (64, 236850068912304555727863413980089867820303233660211674494634628136545014201780137554514756391067151582789959836364763736519357218582572144451082176784570010979604865918459128021832356121953969550303200314789984942650903316285464399435541744969644615962416268002054089510820817540358184371202543193828007829884371812117424506395826094494293275811597393743244950786202005114677582119031241930614541288230774466732019274830354446497184783271033663938766620422702867769786518738303908044755850178932393604733539790758005356111172969996549629274),
  (64, 237122270437748008330580461049518563243362227884743631205592128750224979709722882394449625130650890710174199251965981848476325816239231433893002193086175509707504923294725838458866139600805021652631672478390490690612761995294159328332844407633069199361505555118296324740311492822077387622814115704025847729749283798763047159392517555711885600467315461964145664453406304423998833581546273556293197927234901374942433229414489985519168771123509760458500938341629219127545942786358699041660451671402262268400960609271346684055399072905864163949),
  (64, 77451156547951581204042835537488509543260381829971855861279857372768643006444658412447650633923371334843641168761664049410627065676227367970635460542041126116357207172033946700231885270505614269679912191632759530763589007577276002097124830870256308003970987101449214589202215780386850893582249663466543030928995263836574479838442160258374625305961424344039258620507900197967148319838888502930720852396939266910453559052293935775005465592730570657257241218500543174078404256205648124918258356243391951910968376155586400892902173860234600),
  (64, 4497303442351739164276999424830951214454958290989084681583962004691947211875154145901580800587813900405397256926409426590893244754342587710812607719913629387583442883073222765751664424655811736918443190176644761139651763326922748074248491156836811476519212671599575713888021400852792695216791786028088253764286708974608473829017081575685668724812811162207190565363421343603216162351661305016526974460804064945952670789936716387560999593151457499669668207918015605963250603068542196693174052422615685930434179800109192899283914661367387563),
  (64, 57373843233962054562185353637129356853280879054666137137330386993760469916466814820476088916165016029266835626079544290919080346764858147399724240901884207380090219206857154758884947867362781222776412054219666035476630068888670822510623109273270140451465566699254067076172435107507194712637641479875557570623048609288479971509422696125099032513194266567263981008040068670674595413040798675799239791401001983356209551668673452760506678839389200794949700546907126920699318434710170404734988634149238769571535560604795742023547097533349107288),
  (64, 482014900104936822026410339747608690093426313958895846826628022244970890415063283074457329926048486887034381551865963111719571595501932295473329333730464487755321640994774318654602717914916783899058480017346405722694683235518244612199764379228373936002615743182366036975480095118969783874323922697178584148361663600633401723140716709564219302267117971729058559450545722501456134464873843218613618344061995195068587688721675031012837269163299421981893905814888166510542329545209608952916048352913243690816738563573022777493107179398431885),
  (64, 235964466703390850172352774052565614476551876068056392769599141770084801550549344092843172319300099012454691021792872746744335898906733188841413896300449595917130312839096519229650196283477108410537236305399557080239441612799942022631697323268734325105583227659555380164696130441780173338605880316682107683715083409083321586869241150640598392739926827379694045385523191353066924150894135739818732088103943717863398709473068006790557304375304488984314399644930434084140252538528721621408406638603407969137087674905701595093486150320080159904),
  (64, 235554749165313725554399678218460935799012953483056983521622097775780556714516855861488772878308155469746002672041996129871689423717565375307477516076989769987192156792765099148679174104254248139421642254328011312794567843183454372163636947068325329554039276647073776020169027188710051402166874409750795227254112997307876685362814914884340250856268970936505433037494487379415123515093332673156812262483282355529444475216834293605512654427245386580376249563736834047529060021856865706959072000118102867240322751009283051253783351885034820927),
  (64, 77623749171905893473484898906536233321479896828097994308775345690935685356764287944167118071097989524679146470925091663124139809014167623080324252638097318401916421242776346226069421341698195928808034169749427318904131131531448539844143105970072003916275219424504697482788067597479672237361306704260898409191981975163012104248340631340025399014104315054010274280011039368954198166701976668120405492328950667026343934465800919197334049170578801642983646042632933900007163472616258123638749977798531275058119811793937901548886778613613720),
  (64, 84219367548201963981040154107271014908068669546189990198340915021101512550570777567098443800043056426476957792198986777057673680172661469505120600037230980532347563694970354910860455337454193097945938075821921906070451200554746524584858332673115244814335397750274092983782933985531744086957717131312363193416265909862399512975608538078793380941731053808086739884389253212892942323113553739650957462068871269160337043683704256812354505448984798119668663117088158559643965233400468254223484334241070129009970237078060067252659028067950986612),
  (64, 481302730063721080232016543678402469343815656069542118174593508785742702333028235754129253639112356290431426012709302906812870652094822910611377346194020256165225788210850357251789237527183549515527542637380856123767355932206314533618162655905127341808365766069711638134312581563335001612835475139671245533646755693276595448026700418545755172235700401360166467921536522425170329542727431472727280326659974016426695290706413349017916795851515939057621410249640688173922369319520514940538578090531499977993797025569737845063262317328766394),
  (64, 26233994340408152667819379668746553396879725890703836143295272666718961099704815744737586421062842203311536775075070085043994933954212815819906770078734534110184184880757507991768601446736082974288557429410304128403858541311354952497288884283937583674486764207692539259542431775733597385761950338692202243805040424640900039502962497860180259389111548205325210135420235462691701428996729772918270839155401285637461230479646670832247184038026541359746179817637117360822714811094243540517270825108538439586423470681843506932264142186846685077)
]
private theorem h_lo_3 : checkLoAnchors 15993 loChunk3 = true := rfl
private theorem h_hi_3 : checkHiAnchors 15930 hiChunk3 = true := rfl
private theorem h_blk_3 : checkChunkBlocks loChunk3 hiChunk3 blkChunk3 = true := rfl
private theorem h_span_3 : chunkSpan blkChunk3 = 896 := rfl

private def loChunk4 : List ℕ := [24341705, 24503096, 24664942, 24827243, 24989999, 25153210, 25316875, 25480994, 25645566, 25810592, 25976069, 26141999, 26308380, 26475212, 26642495]
private def hiChunk4 : List ℕ := [24183093, 24344033, 24505429, 24667281, 24829588, 24992350, 25155567, 25319238, 25483362, 25647940, 25812971, 25978454, 26144389, 26310776, 26477614]
private def blkChunk4 : List (ℕ × ℕ) := [
  (64, 26170659349342713363258058074825598383467126463530570491131168378634787230088272551804651119057669684228531342135747565245095194084921770743990588590362842396375325697135940395328019367422700110851170518589032168501152712038295882570475713914321466699671594560461101759860284378001536903611804058685752256762991556778440836414726191725557613278659272388615797374873781085194249424873556815247934633183347208330037608488396622742482003888538250345082655574916940862239309867819384226901611306303222277734276259131722511202158707716032432126),
  (64, 237666986295699173124756534576465552982104878319595991542753755982747386956222176025418892403793660513318591142415287487872843883289312865792249444749856271489823900932295583224272367367913900188745940592186180287214986008970063166082057552643403394919036918774468419604447764755891282241963932536794616667481000902546666311791060099351184541908906750077560058211952993394936386592965894755707207696146922387084078972115595923762243044329381293803344563013560309460361153694362126044172896957126583135975357699917968052847317591673744328167),
  (64, 1092071196212759107131570051240693149073173519097899932816199784262725401073093702505542032276023756039790594093509394935562519958448203999712225116405527862519351015644540838042672547317781270568442269305455825916189802466707895503682749139318821043712334670882842334066146319656353795420383336374270314275375364259904301219839771922691341714368612312944216795654972899393311855895326410837166999659171274237856344765624075214885198972075008200351114140803401672784654199761142536439636519030949438682614267638644343205835030683291746319),
  (64, 102073263534619984302295290502760435030038895468371686472956671218666259071542653405634139203498982008635961612732591739813369846353349569198743165383046887519138838000949820176861511119332959504429335530110286097284985948882762479523339576826917682910933082683767027494660740319258316612267013234897132489147606323484083077821976045445030828661672422726625989444229588725199962248111557553325071588289057345528030903557084966839303270248075265144712958433997183422118383332837343203033996173176775783684163899114355677715609297073574576676),
  (64, 13099681394162270826533326671468851973269336021176981365513934863264195453101885473422696111702439315409916644925191634861075304082413405826927606284476814358815445874772367930774576751785685767977733036490462320904457894951455940217030680770135711974244958751834186286575579585242527980853395004461293083716377298253835680784010442483175132217132104203238128704587173102525054777472178337359920049704920265882551527484126279468343616118109460642741599685735753547696236876158321229596456429536396930747857607772532984248315190869578220540),
  (64, 43614454201875327933898999213647610474332033647036053229790084232554331728467159804907029554656449301510944877587136463074559348638362051549604048799938006652806627746604413648420901811883381540112464777634256529854104381160004370670711215585006714409452768123191450995756976210618105565261688310481043765258729794931417091508572814836826469572984310641032688542108970978410359527517964485420714340121909534618501000256040096343858591059105292955697709820069027587092724580654034443494499196787057107821796163411051134527078198002638258467),
  (64, 61803033618108667893813060321158144796735193011468339671369454499536467493614294649651043759938067646016509991882721629215671566796220255730841477405495754597273708551150288012318838774595706222106979322183290161464087710985578837052985486958286409108139592029303136660960085375641885582411500967542676110657786743452959533787170185225363563553348843014978450106148250500051533937698115259650615960428075187209202878896870739156008042963578625768142716024351504057284341842848642402309664558205032357519904161598622553933093315432629470876),
  (64, 18057499825684693948716650699100572331456146123238388291321915840993774863696566458400243120535959684100000195698645159687560531761514819779339803777034803658216577757909089673316344600510424853729005994307317597479495257697227915877929877259417535707547656424954516299948467678426461362300043128970645624982805932278628966853007247050243133096357000223527208114735490018992640961367704520645048372655694564790157078772058124532784061032645260091159843099326996649992893305443334590354215239758406430952387680023911372758912014803301056607),
  (64, 43676797318677614812852096690298338777216334797556481820718259097640489623734252858211861809640151512855409528027465610544945704883933091795736913050587518615609340941204017923192765772809179290404452989023406793301944926897252131082130752228818154675483692512183317672820395150682545622673378209654244474328555920775036508238202522103020411903997856266826152477112279905658581176840827527983190044412011394159277027049366346657523957784325953135976755309788178289746712559634860645714688846287002212461569934993213941665733367574429631069),
  (64, 486722707606150932728496621182884066034947963673538163429661646112411366530140112014367777241529476057787623497866999130545762449077225150622122762610854871903301051369259655148040493231699027218483450698652693465346920939667171935000099743255055205348036202990985552316718148714265525027410543869537101552133706468228162334366727872107958845519122585230440729524187781450330298469619013472578844285110057265208555030857891892023366731337942989313450981208717547703551489236715122001340932760826153237785529360301381801032100811316072607),
  (64, 44154343542305445869888859311900338536595136062214458582517555774938084116367858742874696504866388648960490048375068597586767669888172897426262222564673601027644908317614367534086188506461726811471720520189813053102612467147603358283593712174357623115189951937047212130741125223151827707739530287555010510202147851423390357718212648768908462781221997989607383502310430622844554350710803443140764729606191636074026895413217529345322208546898289237418619001583412456828208877465804486465622258304972236468504306990792811189429896316438202620),
  (64, 61394241854184638597134595715552875909689277607994152265587544016427333396215907381213788686286328984964929030727215939870114879601434720252637719230471739241424655402459638294775187037997605697188141237829226838316855930236327688132650025117189074541413498898037150770027307725181298575998556470082758363803101067638815748541136884687681669463762137525009973695546950364676607003715980169105148513980375652663502410968976661160292915643895041856439390920679347890176361980194820294934095402757823305610596701369304188033507525490889204626),
  (64, 236851211005139833065698053731084930515294041433533611333822719363060141865628111089139228373306288772784127114829660756241312174961556736582889489555437207763533085039184028759653669396706823336694421098215255420642597320769656166032394406004415822686540502814004655896038660471834528847493192343058444473201360347357615634887553857744340537923078849240610887734313599251884727926321294228072738224078393918870002894027430597177868356793746651047813417630391697014108347758640802793492434619937401494822531528300943031588108145193491374987),
  (64, 149177473322675117623533778225118640379663314374738435614885187850011037215194375223335876009809435527816419785463740959098882962722332542242322926724230970031897495083103391953876855523722216237417803322283452175674261488587020455970550811442755905841163744796593562469196931383000554132131997582029667307704736456394451369289669076096534710411584135244228950891311217236205750266874236537242460773291945723123327206380573816407047683108355038791912223020621340316909845756637120078754310996199188881057860454430530847434685951038195379)
]
private theorem h_lo_4 : checkLoAnchors 16889 loChunk4 = true := rfl
private theorem h_hi_4 : checkHiAnchors 16826 hiChunk4 = true := rfl
private theorem h_blk_4 : checkChunkBlocks loChunk4 hiChunk4 blkChunk4 = true := rfl
private theorem h_span_4 : chunkSpan blkChunk4 = 896 := rfl

private def loChunk5 : List ℕ := [26642495, 26810229, 26978412, 27147045, 27316128, 27485659, 27655638, 27826065, 27996940, 28168262, 28340031, 28512246, 28684907, 28858014, 29031566]
private def hiChunk5 : List ℕ := [26477614, 26644903, 26812642, 26980831, 27149470, 27318558, 27488095, 27658079, 27828512, 27999393, 28170720, 28342495, 28514716, 28687382, 28860495]
private def blkChunk5 : List (ℕ × ℕ) := [
  (64, 235559561026089215808895174721865243880871609048860453772062164297302195504421827087615211216308298979519176109365520835044685941022143969857672670264450855002040628946950203450793941207388628324573192233892792460160331450963671244335143537842643419281459041978284924064972189912478434553968307020519484829512665329883772283453868274806122138086878663218304378109028586785496059245270129838821217470046127091260836588312408916628715857291944401609068069453443765591021950366021632180018827982260510587323173414719260965777638273601499432484),
  (64, 13086933554796605433215985280780385649027654490041333913741420716020069813712243060659416170509854825474015225469538985255175528182501009902004384837904383470728561089071217487882488826279422485876353954921624999921345028037747828879055217814751310982967077524663303055591246399240219485315270822092314225147510361424090093024613157393509613149194424167114542500595417173321923763735729512036820162343802203614611204121892619471990031816105879305990233960072482407046369537779023116117910706609499649372736996247240510184279833997635227788),
  (64, 14173243634400151380349745349484403551720514007973536230513786905955649343245517706455311911053094477233635941807416257764508539339018272874649728568120043653463748425342701380079737339806470052718907326639608781751390854549525302999868327415518809340822292505006572477260717404458895473776795298834857197541916491060756762586923586220418777742741868162626997635517851485162239360989245653388309352441980633841759984458219106780119718156881151320214837836125991468893307593754688602112643069786131481847100054905631201837668887765821953685),
  (64, 43882513355403951087169136253316254065771904891772539320400695490191959023505671388141377518409373911820199481707114949919046255409227346087460438466655815239335644240103510729312323916165870607796873688279773146401015235570150300453823582974892793051636043843701064507591724239460396634226935236370110182886363018640649628234242788637794480783660457278898003706872082284956203021315772111458545657268761500787769244898747461422841187265529440748561675271025144041521771773231130731221316269783974046044654458918487098263843623698708760186),
  (64, 17784600793231371360270839001392241999007958057541308666062375591910571490515189951351604954833238544451534026199676900262950439091463000180308395653896521302429976536720264718438465973322616056108565323379279700043709209257205990339896229202504911205536589006597957291036108337948015596182968100537972449371071061067057504284128103651555941798707721944271662451730193125287188250115154417302458199990631623655773798350623898824442103366680771363190965109234907903793428485082110231798849940370685940155750524000326768820167703221759969651),
  (64, 109030055847334596657571187593124910103983349216999686840764154605943342896623444106834215496917773323403895726516344736568356864472433143156657346061072960134168665424818902918795523343132058400509026784418263286015345304416675472048247338235433065999607709470287752360987640072605975237488377518011058292867246031445680711499479133940392776970683624146890852616180598274379685943702753219213054184651940862406103897065371034077013090517687065790625686218704311410005638920372427464980700982195951258479835657991046135440093427732096104242),
  (64, 31416451186814605469075550699136228116156020845009263868691004114329956911413351306210692366579380916814539383004754838920024881196278503987880567684474723537742711971014658603534577223927487298671393973328285011240089928014169174418405682289754937572710180345884956092454536311007063262115001826636371844016954236198755990210411870432779677530590916507886579632925880523963624366511322523631129964635845523205977096018303949791735714895509052100616062543051703127212209175332336494741016559085227352331214119075368744602464160537599082851),
  (64, 74544075751836416270807185549574364537549247944347676486672134298058991158546661093848135292666981139179028655055164096345208978486187767356667736791439962911524115672290753681023876722738257432393582518801584618908239718221628432594463549318037366881643183449137081762445784834755926651986694456800739524506826915172113750266963340271154537256830254843105739634674680708630837545150124823858418560657472740701835405146532664680432249639967961637388365254427674458581131691505979283592930974009764348454762868652830746353681579495775535498),
  (64, 237055235110578434642753707655132218405285496960689220671919662826230919309605999767228448252324283445339562358631065279120202644373865020769232635673258735738819398532270200663519115689557394823017148099253515612043089557777997669473444990115654676328022753419186678447311900642971703244551680990503914840794060370000173054600456613421573406817673480528263173244642975287826806523843727352618493599667052562896936474606422665113821994881345874467740033007528126031973180059437037082870429885939317637080639448419115554753822764262049777623),
  (64, 237191034629322360684973249994314616435585061436995544323290915512700323924537814142787748823058365336389802731325284924883099891611534909864001730318795785133881073490414254661230359741827223469093887442787750132658181951187498173467419446826517328305113361258493841005014325896039477402566121328940422083411061826480246214644175675306162328476043633198051641538275822127785442758214889426505746242260717554067174517609637469236817579926267261054239280587345452426845896272415669484019547815859051451340445383392768180628596282510769459499),
  (64, 9130859782343142043908981523755460796786392608238568350785797490840152924706510039690602590457065917652320429066055585174300091074131826652915302705952388247870114793420917609477672926984870791122153458046874979685777345184573225651780368928488603757405342518901555861073077354585320353754751367586975985873399855732323749630970145221561682208064059827539199556085733272469069349673983583614810851318163345185545237765509416091234045856016813338205700940285271168301011386801822478592616859498841431209427757446340130464306410295084713566),
  (64, 237872852936083657423222990140154894524334985061230454577483015817308476661951792991150917921331848095957046202521118002326822982355083496870006607934509082772105680952593372058266700355599498318218755638478903479561067681184432624717256263718238581761343623640447544562912646470199482372839978750028072319067750925101000470106043873190776447762111509143843994897921073577145629630281859912387867318245396858533319991613791360658036899745579984142358294064437059282332042260556688038779057219916450403043357249794549560782328612194101954935),
  (64, 4702700246890699792736114594193699536972343445591771926968612131244628711896374608149029656894239217653143223094605178120759124549563931459942202804746014814219275108777807651749986108673286777491513793342500869308385839541814215559247686635805393402085768888114633442340739316405584111557264332757592649488955827428282297266687697648071639676918619218872369169171617959208432238825099273185136640365365740133686015178826427627485818857696034219996140152238119205425773388421281330008210979967511519583900915071559904262997287307679695154),
  (64, 4388020449987129814999124153093917696786640669956248636230073084511937484857733337328372329634769015062609832527438414881627129349839996329668258338175365788400634290943398339524911425839595532256888194076827524978047335591573807001578724841572211787290884090941867322331402656840941386621791848919643788471640799011973781495792486741515899154254729445046457129250778843406101063704048576479630756457629529211579064952373684744003385657717403715376211922679475094412021064972667908078613545173078084278896270179278264429773272045943130051)
]
private theorem h_lo_5 : checkLoAnchors 17785 loChunk5 = true := rfl
private theorem h_hi_5 : checkHiAnchors 17722 hiChunk5 = true := rfl
private theorem h_blk_5 : checkChunkBlocks loChunk5 hiChunk5 blkChunk5 = true := rfl
private theorem h_span_5 : chunkSpan blkChunk5 = 896 := rfl

private def loChunk6 : List ℕ := [29031566, 29205563, 29380004, 29554890, 29730219, 29905991, 30082206, 30258864, 30435964, 30613505, 30791488, 30969913, 31148777, 31328083, 31507828]
private def hiChunk6 : List ℕ := [28860495, 29034052, 29208054, 29382501, 29557392, 29732726, 29908504, 30084725, 30261388, 30438493, 30616040, 30794029, 30972458, 31151329, 31330639]
private def blkChunk6 : List (ℕ × ℕ) := [
  (64, 238416840791223109890013218868889596466509891022819334818503777938444301240667622790235839541749503581192534053108424895605097768419971605750125895484234388225885528873527461293351356543368755869089708218048769280450666616760042305913667181862829066338391336707402632776047372806898977386479167750826852220054019894954103052386672382656359759036989846473712697137222762673272538861780379382979162486940031020675373057463199852442461813034746987758580545363256910231891889118095858801619386165287888058629168985571972880398417368665790682521),
  (64, 8931095072096508669948389074736363765802134724021852827676709693124892638840633262730248790293224165062294675860271935885230507743091575884336768032255195715893715884483829224666994253443735852922277984312582076309090009690496106772210113593129068800796392900847794476998073558185393820897892774249130878060729260093022824552811556272313274154532110596010075245932168987537148841309040570251569190344595751483961049111148277579808379631833770465644011120031949071826641549234548682832326535520711349082831983917561532558367631660764561468),
  (64, 222202574395500431185839279101533419394877008333057739762478352183306024525746272132481026921050696507038375158615402402392086356471927843489465947179285095188551569253698322095758191536982426245991025050794847228644499055349085841248217112736763795145552563830765820088259642017125830240739631401032662860517379792758329574979034756640180519762192108604470518108147038440405880288656867203660344164043435225556489379366516459002214759914769833466030297923487672859112070943765247499535617269292422575717796299438537129228639953477501083),
  (64, 4370453331433171804364307478290946084395361901545704211127321937966778427024022977256786173773025134358192759226001416274816275518533750654078297514793474732511490539721677689724757884072075447053552664815826586786251260505778832322176060077333796470664423736527700513903044330183027229876746710441272039898659110344235505809837656163972901268058759101100979143638935177164161796130873078467490514628382195125446680863997160065828377314047890315337306815711242604501400746715497060948890415064511699097863858864164665231823135279612495997),
  (64, 235556504167844213336892465408289507003287240990316579283301267462864960502675809749670456398923729949329524605988371380767948316776737690468609195585363650496308607003982005121551837862144891399461505875714147104223658933335039524697920782315135582919560259801051822349166542631724916254379262386101223853195598573604453855114038170504502842177340148111459228787281098536249905272611470758867261915244369152217603586959407082558769469327879320450179988695828070917120335848085238351690325558802220266812587999152225802609922512654145421952),
  (64, 496037521034978414144257152650018744699586250579287461870531467873798968601303585890716848501828454715037741781342734593475547328419391357474248706665760783233244502982001801179510833439842797755405971589213278645920217112288571344990168269521465012357020083256899781807880711304586653330451463838878951370182996595297705393586999646863956689469780577115234777327532752339916668433190065046182241498821686476152559781186555162595602039726893342863047355370702781454896547883739405743531044536546175350519683095610889739121205712330555652),
  (64, 65754277629967929824453741269902168782845789578725872073747453915665859846319283767170786714975763515742911796467775104872011906292986165031524275249603105431766252212170720493419188070632527435528264619362619262929694693902823293553185374645411968204979051438059945343206232511740767669517315552871137030954311253778129750090055933256222682443853396915600883943337751169605651861705616871906593469797653438851889725234398431985299575705810053896770463208213491385920075416310341697683639386863253940062485142286761435321030757281773126119),
  (64, 102072699202056012902438697298540091874251341530958240406982759304624970085122804952165907454229280870815093241358701822767575708462451490949114118300734504379068944059600512883642566597488514841759461306521720041591885552574440961107831887385539224909482118069992042069088780340431006939919619256279008817766439357854701623867278206655902463196541392323805523749882963456840318219472861208373128390408216228726819664181141201399670068408140747356870054112972601243481873513794954321612924144984729352875680508398516456880387104381931688253),
  (64, 97507166717963091334398577921374938467256191222380544768485194701563495699954774064821788852228594150526180545607916767452641248186438651027640457993550980843180037428522758553283693756095735132313958369915209755878806741016899309676067964232185546986779829642504041675185554544418875301839658630906972230881055748957520924368523364530389161527351609580303865529075754755959208264213262758800362685690267168601541715203636439688550025744037304878168720118576632913392880231882358675045646057762815518072643609449039412284658334414485522241),
  (64, 238076540697250342544400252433356484836982805757126136984204932638717539788046771216556277134879263672915780599175775289005161325132603801052418418510238349136383863939325845967340802159509787048814602750317115568007007125364006365260819850184801782695386221500186227327041634653858659181906151993862189313600442452408457512473516105316398216613321054102228536772375896216530368325765067739672892783127599805867267511097195473110911821110710422897911750846250536208294255564570998926767413846564963871749622753073170376065883602140314403938),
  (64, 282247916509557101169917359140447200388821300084211282274031702731626935664991667339078490421668090858880221489806235954492162669446767219463184586111715101868975606824113363767693667610049052558746213914963616178449405703098570882415967369510932823043357794068213503999558265930259529830627930429535546027227709886137345403850325710078897626954196219851757383513276391631852481197536261465907521179324061442980050087118378866425991956181652900004879698815108237921094462305055644825482419147869323978788105226401957402970268768311260609),
  (64, 236441393261684946116115899491078347618760147175407704211981862212947459680482158849825283712970091915402519809242803078376230489728240901756951621860224099711630085614493677811962258728196770081499032993679729539065915099824604603879583449929861641320547688823181945000494321069983482376876986395822763928032502846132407693178375755654514077246395158319879107889188637253369716872783102991862029484594581644277405135092614388775947378966127746315188529936632143085576395110847365052194482214932765867773144788838938243333589481181693805742),
  (64, 235491723782470350692157189208126115127366177017515227568838027717795097462156721290528660871687982273956619629175905535545220403543415128687851118901015867703483128445734007255780252397534187026093631949578567253624759658561235542373972904834340799708948404963851003654868415363499263044766062693377205125132703228988940783109295491777056455886334923512809587874882161398003424254683408510400302049249813647567784084040054112364113879718522894293973701943450124648901278836970690652550902503931014636628685280982547463272334194088899270680),
  (64, 235555577798203509410847979004343099601353547526439161826446492002864930950687266547063611718936498768476640487881090113664495245266086590472904200357493100864134541916509592161613369181125430198728545323219258837088075251287517124527940270740685707994795981688160393017093169302484768285364717667332595315249266871630150638505510296996787008679766424619791613679918919365950651237920684679715656064244783307358492857467228789842437602673211469998104940420674857182380399988422085257516933903316123220634960743778219052003498878484988756134)
]
private theorem h_lo_6 : checkLoAnchors 18681 loChunk6 = true := rfl
private theorem h_hi_6 : checkHiAnchors 18618 hiChunk6 = true := rfl
private theorem h_blk_6 : checkChunkBlocks loChunk6 hiChunk6 blkChunk6 = true := rfl
private theorem h_span_6 : chunkSpan blkChunk6 = 896 := rfl

private def loChunk7 : List ℕ := [31507828, 31688012, 31868636, 32049699, 32231200, 32413140, 32595517, 32778332, 32961583, 33145272, 33329397, 33513957, 33698954, 33884386, 34070253]
private def hiChunk7 : List ℕ := [31330639, 31510390, 31690580, 31871209, 32052277, 32233784, 32415728, 32598111, 32780931, 32964188, 33147881, 33332012, 33516578, 33701579, 33887016]
private def blkChunk7 : List (ℕ × ℕ) := [
  (64, 76719023767524907468699235265089858558789578254240559936671060260101228349483735719893471985364735814430168194440878424047210891968918479854180068460783008165196445444600691570980867285343219886499718151869992115644423553654039015596790171212934872043925689186693723331483269761070743192506697109062628799223412292101649295193094653145265870950657399607588560437758332718103820057636863131806390956695385878405672951288379519620823887363086109446664277853623314543959914092088486058308088712728524814746784454463636920097266855621101431),
  (64, 235691185102278790362501228505475542332980144058369714386267672339067797608043359947283980214229817214512004441617466885979478192231394641000556936280181832366947799680736657294841345265022857121434167428866700194268877998786708235107267136885155606002518587588027059938695000970236007223136605744794477552291916418940815394570505225120004435904684938076463907404626898211012412647738990584316914302418323724192319543357779613209644453040787441222274042463866703375943214088118491725092900036594925969076930568725622051781279619846412632633),
  (64, 4374281539215349202481962679803187198048085120881614643008576783143528703350501578843400221839647054400272518168458400517057310117619673563946167765232442716983783731675975887999070662801854090193958128258219444244297248661192145301374435719505813257348509089601458482587802530897051208246093574708910173500440136718940579739580037118110010745686846038511897881845284395321551972425464336568498770398851321928513983326877808440996411870171179776783925170315160377123184411467587847584395116574222324481246784895039449584346541241973474081),
  (64, 142237406998738822259174858950517123925545627622057648208405456775915199763921253154921285678255785588359509916658809877404334982262207360344073861644226252800745330512026889645918968810590644803915280135397050251171566375866490312736028770706015623635885984448909392871268250418028892592065871843195647073492926773049777267674917529999891063784743860433659955639259194407308103697527686107421110679729531284169752459179994972991768037246641187373522549236389194484789884592238344713749388415028851530083946503373571577574689979666333754),
  (64, 237395491080560596642295292572309403240326170189626583618562684758520986401578972727057828473390049318899855309295314328092599840674261038987747508735680300222745669350970921148974834330396731347477223334664242306413273231405466235774853159529701473313229253761015788910454392629732213969438026292510873405947220000165675984100339294756609570541609866533696878963477720460274355585792327012576312244640219948688656354008536107576963988663789150365632367512639257047587583380890854113589116054405556982828226955531251825272343811467646601215),
  (64, 235623903532215106878939134569708425083227908412158958487684036982016886763140546857649403524904405171185901672249271399757750111299970431283965344233601714115137517201092390313543967760467825308938557451858659191052199326072307269905363173110437536104261989913345440705754521389460181448630644212188461614224306169971385767886899356645981327755124513847324004603998989163999356372667412592892601018630292069389751263770433154427102755504448245119341010525887704027569191262482989188789736419984245443704244941278835964112914367425901036919),
  (64, 235491504675484602229975548787354292465961561215549588462075533763756050815832281889072966706077920168263384273304520974783066891120552395923884326835792416825597999689267782681201569258146679181440827125783028532052674868354115860313103169709143230360312516581667186206250617941576110883289652118192894870205513716067272005545770260174509906043453154616163902281728695687463011375631721769272259120272012778085774991120561394786703442962218366393313499190334252349082392971806979360279892999406303477459387036002989638871171539623385564780),
  (64, 21810428453270056410808953810387022232698346000852413022128306065278166602040466079501599610012150068520221543707329178328502462447675313551562740322249063721580757156524877051510380467073949984405551348865657571953552116477017034113813808984055376994269347747667709168042386070135571573106617744098615868714139360826587396151488652720742771931622178698320270426680708912240470522863309335049759832558511850633721641525990782060855714911274913627964732731148147248205715923766733984290825498008768815568036358337546234854278549160166494949),
  (64, 236032135259036214680568326822127867496762874258346662519148823141694639697313757220756619118783843824581855009259971036411412977337462665347977922247140030023873431197674833607579857659278673495251081198250620749178037624031047093458351472795796933124255835409497937290711079328227117202974833440852515458027343358140958949677638872007644640079615157234131399464404662923713081800110367616879200881875733406086635306811489127389524465162509254592124863350468477823842128476741758091195812592264187509086816150519831896366888084542815799454),
  (64, 278600889117129612201962111566089069812513823583563688611890490923511288610999463214048736583967410454633125054229174640459915612063612683111723655851452151397532409115873312314812293209954767461877796801093074371272261951798627370318973254401487460913656988719624995463815262805430798507529718202005016434538611698782450994614822688337589180641125814889326242190330125754501163740440084405010852584367939522428760070884055529584487872057749859172438722168020193701144579406670482522719869935216403259126607742441355306180293918856320073),
  (64, 74139794950615575222686919568021240920376565648888404513140219478085976027703384239070401739408898678735645991106485956074101301103890473667898693950870617783254848081751592204707827418360427454809990003003880885558934938315560569684258596522500241438319945633060212465523568380708105378153533732611089973026611209681789251332178376078406863854427645008172458181764298041138374068173208074343070227206153821663553353809659834190170748576486814453547822652613591248060021142363780683568162245362189907749776375414709744313772368480220235532),
  (64, 235555921049516101480108142606409018575847721299419057267272710946634831269937686722916963490389366894462326064692331575307022586540531253357739687538348242488748616934137755301454373213076281805692590662539718951703273873077493745473700522125491134160972287540498075859235436647518712016466122140850481441758283059100004671968596932464871220394232187357408005081594316199670229891508680300438234655971235250537531604519633314168362514022668641782515758390062513420891345789222604117432802781630032152823471821018874244612188547169276725776),
  (64, 13220952182956060376424885122051534478945680140783833213099476264757632655040779331966327076978082209806275555049057235866223126042472263736308781487788927421638007505397361812865648487846053690668018956010872541121498849501245582415981947682438830468248115287423365410746455592814030686336215372129331353873807814459622112354139173050793946296860396904003376044808023707882949065002541814338550970035971958577312489761696872406709719440208283471488818355221042699665903969589377675343880606256316368702582823558857807407636387403894493943),
  (64, 39253452721542394945405740918394778077147123881481967618016789334107459716799495858999154192752474149606034039271460186356685734273450958532530222307438618781618201755368569116457062639262043819859987271399768675816803197086509957381286423616785652939794300481656035062906966949232710501926684484947570615807679975511668150270568353620268723578517119532998060658522926891251930691467952563068742969997783279732726151593286541098747628619328497199479807624376244962893812013589456383339400900236198722902567239207265427729227663036748335013)
]
private theorem h_lo_7 : checkLoAnchors 19577 loChunk7 = true := rfl
private theorem h_hi_7 : checkHiAnchors 19514 hiChunk7 = true := rfl
private theorem h_blk_7 : checkChunkBlocks loChunk7 hiChunk7 blkChunk7 = true := rfl
private theorem h_span_7 : chunkSpan blkChunk7 = 896 := rfl

private def loChunk8 : List ℕ := [34070253, 34256554, 34443290, 34630459, 34818063, 35006099, 35194569, 35383471, 35572805, 35762572, 35952770, 36143399, 36334459, 36525950, 36717871]
private def hiChunk8 : List ℕ := [33887016, 34072889, 34259195, 34445936, 34633111, 34820720, 35008761, 35197236, 35386143, 35575483, 35765254, 35955458, 36146092, 36337157, 36528653]
private def blkChunk8 : List (ℕ × ℕ) := [
  (64, 39725681867640512130617430226646514182121112096247106059919581164092830593720702878567840647934706841238234146466861729553065144939581109339001997548776668502022612986288336161657461876924383522459767550154178859775937656022903048164930274595879779375411062547268676489802628654818198957860729652986605550644622802636615832798768905895508962148821036679134563534408239150250233756910525556416761530196771680863825484693429136390634793219111497480599138979162566221562512498214840431137001141617591881685567082085139674919031266755810493504),
  (64, 101459412169845904856830177482541549329660086874398578521588248139166543715177618100439852876218189724672869467734213393368399396299620404654165824513517245779890193112856152984859741031421533460634177057398436309517735648651348494112048519604570204006067417977498054214775574337265716768810443773499706181798258614667993041911564957950875481760154427592640539627337634120821131101899039911681173171537661745192537858019199085648065052631229226259754647794936628882922002892017643037001614285176400433047543707472824049329845894551404152869),
  (64, 210489596304293170256356979016833384741062459838465719175015383737560235262810323158417524373817507407125090127636197337683051718852456669729128072009019118687746680303676650347030783692738439702611083484490943336235988383768005213208003215221279841054682732738815480078547434829261446135814666993006612276274928889822744141371902267058502903810446676474859950775271311892356901972712616780610759267163761870646077627430540954516660074334316501542022468808810220243919628904383500610413469169605169604452577397278055898916268172793415593),
  (64, 30535981863696717987845372983959218863168326440531062039244793798936224760455293294097497598230634429202265808483932827975162710072422346626857180468765959096982223119468787206472247514456951108876584207780602594217258832492312922738510633170340708503380394822817690899351346567197015285707333276077756298202666814584709452966480699677036818980319261529280312174901671527621877910946623812303530395506813740543142458284197634648386680025319822446910263150361066252431224782357878941790719876643939780532616085618925655675162120633108792088),
  (64, 13361117623724721400339575136458261450894926970789027120998887800420669054551033502274335475701755760511257855202398735635619213009423034768737340495926947779703655231703398201270633570791924645656093603757434971039641560569581696788229650871168445460423717850699394076622949076405836536712914767336878966264224788067499916326505189822537868975361571325627457086035168894649015814179332033692690681578971105334235709464876786039539708552197761983634031331892097894671576921884444498314971429340647140978652801420023585607306255325647536516),
  (64, 4503607206735018872610256357223228908552678156303840719222276470346867147038803468654465294287351296190028520414058070001168371180538405903157450215779474066571012727727501156180828150706446096340680148885199922674411031587195874593577095465121688834834832049203637718965816973522695883184943140726014445992976056102746044049381200644892548447114727249680972770268028732859925867335191076252003536054767836835110460722364291074161129133574767589236046659469287295213097321211905556610525762039674562449256048870491375309280511867022938594),
  (64, 308512203133174080528245630346513798634268221159153728342163821888204913806931918572630046739174683675274149528052856369788727849376606018530323835285776397275940904381262645093254176615266419151937393419866685192057466694134045840064241994309488718421262676926063485964427518389898548467622983790171052661470069505021603241557247548530325493618089543052520309310903370299542578146017916646836475456621425504938506859844567986721017040947690629957245511441036794327438380458668727341992201946568019839082212920933315839258050199118415742),
  (64, 17449643278870406131915236379840500665391356019309685074220324887359575126956182663928146769693628373085286346545319427487527792922842784935343222538199036725636910507128136990679214908936682529606814159610254178785041655728082871099894667824523087155899636058144913108652688086297000546384394789804993727579206456050130250155128832901872158797884798826619928504570166319081807731484298660336054708008453094939652439434507736930680063689961744980463505085972990449356135856397053504633961198433640910142986756788599487266095939458117081482),
  (64, 237396669574495549336242711689228374199903153246849464443170661286314345516741461127935139681728016335485064930761441138533733902799265222431636024432463700968875481687757708986268967703172149239851650353024115983834070641572513736382499544746118418172018334494859209450785522331375016373184345797989230720119217409604152340307067447306042974294117747786556045615888466582607710569192187612669009583046119424072072177675091243624800937072067320632133788608840793338659582898664979398923933303366492079522870307802035863458518518339647636394),
  (64, 238212250822195389960766054424334048460421533298768783513000657862169593650340161955738090587542698104392108549311747983144838109703280430706192558922452907768711533416915023214573087779616919791066375443734524933810336067862861877399786545518327666127865543541123806342449139087202780779884852266532935323231496470700726367942939149776400364219736464088493088871864712456976073344665958186785469191064228866645956501238515913738337310885766625205158336038409933152712119094880488634934571174184899583865954151456261536694094240625581162691),
  (64, 237396022078844154840701411994211417308742762701340374412846291288943208400384104031696422761368471879869722340140217496842042198093678124739678985323230986526851505551662629361420962962334479766241163060204688940347780988817074384341555569510703883942736570670482390076233030087034010554993140670113893229112668624376791289545482447930113971191842023239813609270855223915483127797820330147676560220486118532060100735694760580374766573304245278156150428171827750241658096149234312334519830073336387983894696586491038856766418023547681572925),
  (64, 237940683617812513686567376682519423718432984019814920236149429748035853486191057799114067051260952308785717033747721540232887599475029743810449427137731759080103400675652148373366219691640988698915493734458309097889739137181351408132345225178281988487100174500692125774401456809829783869406506546684323054025657018805720244794884530502488363422622189012479336021312371807234651084032986505002055643386099970490148704377545218924450978383768671266899300230340112409062774385869356347646397990917002030403451038631770793027537674024748394328),
  (64, 4373690364686347031293397419877989186835563543399828260203697822315222931545765856204365831448929013522269838859159906300756510311111595046964055265992538618671620114510182329053651961515797255605104991190969778674362157644900904435988597323507810985347653504243268429111389604405686202609923493973048929305256370234772181746292243682265266873560921561150516245842953842180160651096668814668768294771365787763969331414984802435816696039310089012442586883691427445070304200352500420414562080543113569770727908368298604533895389969882567046),
  (64, 209942546499558215796716566605578304202981844294163284773845443551580543905517513863934067161792313215913522809145432458109691736155130504158988221697889590268842243175528756809470236012605480051842497013756731292855757730444897601747886318077859800799244060050073031280403469373179034439712612441145503213764424935803118281503689856441355835954140020685694938483329423743191580753434726108128044436341205580878247013166032573804763618595068836796985741088084219060993050273727187960694789313943134354235816613633402571812424457451735173)
]
private theorem h_lo_8 : checkLoAnchors 20473 loChunk8 = true := rfl
private theorem h_hi_8 : checkHiAnchors 20410 hiChunk8 = true := rfl
private theorem h_blk_8 : checkChunkBlocks loChunk8 hiChunk8 blkChunk8 = true := rfl
private theorem h_span_8 : chunkSpan blkChunk8 = 896 := rfl

private def loChunk9 : List ℕ := [36717871, 36910222, 37103002, 37296212, 37489851, 37683919, 37878415, 38073339, 38268690, 38464469, 38660676, 38857309, 39054368, 39251853, 39449765]
private def hiChunk9 : List ℕ := [36528653, 36720579, 36912935, 37105721, 37298936, 37492580, 37686653, 37881154, 38076083, 38271439, 38467223, 38663434, 38860072, 39057137, 39254627]
private def blkChunk9 : List (ℕ × ℕ) := [
  (64, 105138365923032347186769678906472164022780687831988284769699820518840640085585317045691920369916160050416906212021177457260730794340078211654533265423256109920043730583730983792320442239112199532153576270617771916313709563959502166569187992401611479641438592878877102498039747416126966748101279124766555275976103960843103860139938328527442049454862097906648228262986810420677264768820733077259265222867220535352104535685403747653454105894751148560791760470335996833144379725265251709302230247918956527287126145674925309869587795095079618270),
  (64, 238758072803505094430851385904022287101567112772754561678209240652047623864362413502257217394603856594782238335695580911463086124975488734857493494677420636078502901253370097564060230131452819035023415025346900792186047111307125140072229765831994666436480437274529933379386329149188904754849263867060722143788821588491139808816450394343528597678988606119085078349173684235593732339099122155241549621716523107479638961681353167382698379145008729897545323233202651874069123811490059799010822177314775674920466625125615853809344936612338205713),
  (64, 236714467992748919321216674459273719030345376255789570340630678738664675844651217085574641601894687091693351400050087731919321654259768378365754334450018107633363451157294148857786046343563991931874367612110928054588550150704127487109210008125946599660236521072833920680312094577305798069588553365455439815060735358627580803230326775072656800512431216428744606553691315937287008953785839321515420343746712278990487163777761859827216091935144376368512032079942781632365342821691191914662610495059814516363447907667154168477374382409244542569),
  (64, 238213229987152128991899063026934793021197595315833226050330677214421469952770906340348477654562440752872184133736965026865836282088839239078330451285570602894485425110943003720455784540049624375537636454046024049230919371717584398674772076793950531797409269921285719141022671656956527699861373968008927634861638915208566959491473564654718541825721690652416377167619744793832985659002324485323340517196662092829728493790512390305992456662865706308645658522555858495782172256203413620052811167962687573891009146210800477732643764586640904929),
  (64, 236987568524140910313188818653477638677315960225641213407441018291268480538727819643269848026427503743300249980767905966775945407780909122717907450270010101644377901204636999447825258380850118089378045931852069061693534486940079522484805920637383395975822626976719719866521734351321191253435205032463095373157861508023445893332381519287572986075626576806231016378153571770722855808459961165298174622670064586367969624093461170605137494039332315452458632121234615301874353081093359998512243890513699986422740748886999234536120507361566263604),
  (64, 13091451242262864568602206709760660039955969213775182021323651049584421154161583906707062848741228120698139204405064723936059048660459096616405127307268315661901894390083139551568663849534129934522896824968893621135412913382006934520340580907498036991775571628923441197923222145938192542879851368042391930373587596360146327907914790502329296814247848571813807737550826957965863279259429057360406490635186944049073650384103090828613107307293772007239303317528181486142595191655796583481045131168901840634362495275317460952412319228498543756),
  (64, 4839379311783399318132306346766618437687283751933529368631197851911104207498559652536460589521022379948508678974341015793791369996566483869314258087657523670025099210411032766257685039792189359355762222010096934286457489707003306885804535322550148892330182143117448172462774810227857246556442418976582891361472191163067184442683131018220820423560948617790226872677990481866422606380327774419663974734014252772908151916584093279683656715629120814438935384929136383857866093255733877288439673721992923176325027365475708889599358404615803106),
  (64, 97915669940134397397479722345530461764177610498203652162587026554335667047641665086407326652267717443225858104250344864501314164592831657377054969583664121088832609612144084596128156709818587311149496064284755574922864242875148800740324528915744244985055101264267723350812434008973149158956547469609972972597911579693453717904489336893633631623935172513148195724468174169921281380839471392255474297556200344861924978932179359382472814601652633364897811200374625937369319683957386490518761714804454764271253059819533007109152940869254453532),
  (64, 48039783605489607320517981093494206490483560635845370575073379103855468388138061989377600877186453207778906416865178795731512367043439113215132582331814192127810269063496194072773370688426641026916860151694566030937154740675204534329523381487361184606922044034564967226553137443458516427485832269471585447889455498974049663009326246904059407548998205910984471626142843222910856412110445234759424730310961907229696093503957217030159862833800326615958908623462118690719328615588138964924046238574404392496226149161340671260457427504207169869),
  (64, 238280561801324081057573212882060983970512969434521429324222694493828712480910423295637271838878184327842005198171913157306492549968954497548842318842560313380164335990300274157752027725495654560369733962673268793317269066950189571622822555268397987170609757920641275222162038612715269773165758729378219610417496738903427033335562599676300414043630175691141770956666765426004600914477686195049157088410531823833884310592825811479694275221983822279747111248329666825674949706533992921028881729826594464760546655798785700841068860434240590312),
  (64, 31208365648260826040870828986862415823453960609272102382003635933906503907486434949820673340803334695802536599338469146401308828031181322716780308557198456350575948064975651093789646640256381061512308020613212702111685595635596356104607056456428578985038127110267807094581241502873995960098796276543123608006034033696386009501686005069470206691103620620061898900109945608997860432264720428141480159282037951599180967895314109377494707506364744842639957496741470954864247850632327075089240034362388298943585002921306324220311062368237945277),
  (64, 17448742858802923937598214838255096933436868678631252506420729141338748457458530664424212378408584193039303147011589032017264485568317642969390664902724423711869903317365150330698440204458356324078965787772384068105531171084459544189866051702340828879596139682199687020256925553439304767096594988760841787632173200069180720125109170316731907160965268860425532841468135299864709212567583801076098439791286274773903364336207314331205772544896296313865163153177288548262196259003289893177960234661388558248103782894235689745854796401965007536),
  (64, 85790495987221080432610071519012693006916619122289221256105226995364100483835108271404957047941572890483386150814536021887427599198010358349710231605453677200857835265408967540809145553029154036658995319289545743841712183099577410998758141080209812456185568821167716950205532607267921978509815533591999027969108078565153307802986540395395498206433100711031082419650306905217806072192148090101391633532112309683897880944876280150637593896902490503965545617653239710479368364704529320856501123645447392844940884435359492201147584808948491),
  (64, 17453276854754823935985872743582317159127010362019272870436332564588309300124725957456220758373577183949631015824535275372082642128371438070484315870463012610822954400799065261904945911026299579332761426851039980217256425406972491057248622026548870192145127529803563084686370133438778656669036962570029618878905216174170612639481579696421300766697999755357944511935614941713563754779724029388300029764193075484539373387092072511444454520545888427627677096380779506821638694768705138760921064707656580521406903761245368101527600690647535732)
]
private theorem h_lo_9 : checkLoAnchors 21369 loChunk9 = true := rfl
private theorem h_hi_9 : checkHiAnchors 21306 hiChunk9 = true := rfl
private theorem h_blk_9 : checkChunkBlocks loChunk9 hiChunk9 blkChunk9 = true := rfl
private theorem h_span_9 : chunkSpan blkChunk9 = 896 := rfl

private def loChunk10 : List ℕ := [39449765, 39648101, 39846863, 40046050, 40245662, 40445698, 40646158, 40847041, 41048348, 41250078, 41452230, 41654806, 41857803, 42061222, 42265063]
private def hiChunk10 : List ℕ := [39254627, 39452543, 39650885, 39849652, 40048844, 40248461, 40448501, 40648966, 40849854, 41051166, 41252901, 41455058, 41657639, 41860641, 42064065]
private def blkChunk10 : List (ℕ × ℕ) := [
  (64, 237530738302455744496710821979290527795750246932210048282189590890113176580805129045639035542186397041265678904928254698320050487190747825329559672433955328497502155408533351967161086140714820289344008527818059757710906247342714314173240207350092485023782143009246216369044536226835922495309563836315770171495238253267213855268076329766909220848370225534308561286340667025071047501896423761930107282579065734205165104678482837569025200678358781978068798946505722917928128460628541954208197516945347051429177229698505426799759957639045460204),
  (64, 346027051140187021680002252309364590142179040866145973341751527390079449019410369593067240165482180338866494508250356580486949504296145210256499212714485924662913794696457218627544291430033669043912585556849624702020198937589269688444986058406211208874710689573622393943891907211215530324730836829135515021221071347108229221118112909114429534068831286792287257634355281431602386295324584625562043854295891429052406312149672151706154099192521666991397381411703100350478404570094769495771347690867816419931849917432263995799842917684676770),
  (64, 238146047185108290473070726969589799405942248945687727880326003900937822007634675282949870763863134042836965580361180643842803207839531807638902441938021597352677456274982206848877280977110917764077742704837702544051190601885154019331280254764752726193656605404455062276035622318919572497099365539902338404756707981088461040676690040365111391915974632976048440657435342919691064493981645694700705757791548520971241244075274632986349942188853803566552502920197966333808402358081817065391684042050055850032480519836801553680022814764380259614),
  (64, 6273037061274335804505022840504880322220050355952455393987010503500091950784455129640006507327679845255942218973199119829033087263189543038291202100421712083089294626293688793747520345019828500495499286995325279208042699298813817643918599255493452544579358874513773647024772152918159625578044342755398184186989234101942691341795290999648899914608799216468320501249147439835547690231994654027646704716216370544197728813014592693538881095278685980290398185327163546487764826064136413381199835654172536801148499966027774714652029643219534133),
  (64, 237055820548441721976631155437951793208462205680004936523717037684078014169100048156342529856566387824380171336768606300959663693382530415748837474428130097620139138054579149506543409065648935760423156186620983894149064453255499566275240551039058878935497819349806729137638420328622761965086746005472917609145152319321521595479124827772408406353166401470499885622384778633249806447153987409738899131671950237640499155995758470386850558451828296194893075788311770958412614729491345406448032796207375564993048206799433993274327967036168735447),
  (64, 235767978430726519672373706326922088030647989074280921371580656438768716814800270636817838748132046606638656041949408481465019440957284994092527364156417060783857564818226137425317560301086232746897454249445355507823537452396774262083804126641516630374510542496571447990181087726547378043211019074289024336278562191226371863247342071532286392086728829131112441683948112434045532022099388896030814884585979209175722256054441380153630369501684698928088106603997842766531802273154839557751321206765505046994642248260799500002700978398179953017),
  (64, 39316419657931012480504912677259234203657979958714889295514942084764671778732908449843026475143373310530927879066606887197682459571427421522080523086444293443561097674000237301823330106339452906191611266173215262992608120251040091877246665131873175796715425124947712531991803521846049832974498923495275461771400830788438710337909267565167168587522665295795244014220847504754060489919079154014117007482704946068433557179883770056553407299806145281087076138746408812973861980558120460798534273343948830277323434459858419881148371643003842803),
  (64, 17448549455898647308073256695168201481176224966045085066980839189567720308494650509038963907439055463514215709959520942184339551991142805374472430046821739528704896991918999112747916943310534478783313290534583463306472041644917557247544496799949972436538839194920009838873955529534430042375512764342133616773499435866288618127952919475851737023667830784675257772364191320193554778281952480475504808707030523777620249177704809935638888216944421165639478944697627464095481873801589512723405791203834737750070522152933469036288052067221833196),
  (64, 8999330139158770715673553904816694727681572834121011658169745144149078927026354863611214435071836744262881696747686184915277855354213807550207082310329626116892433697381571661076225694670145801922405525873904132645375148593564220598600895415096570847348688244549353439747507183004631162812755838225913639737069267435744313655990783235132298285698377340295458705538232447087961818126499584148164521610566400853521007473035541080442731859681686003330589404084979970253904373780004046021576661696745877766557444272620019237592087545052674021),
  (64, 53012530238054423289910159562551230441031926509346019839065654554522635312177479652325399922177732977771897602770714235387899972532589093694686155488323159710936389383675960980061318108632031276962928453112540263096132118461427380313989996042799312107770449560592499213635959399173420972936519426764326073950954274833479598060020400312268674013862155115693645407375705983414292266326988973946016840219418462343604280130331960727248501888332661488568695308050954722373639029721807496300597231258817603583117947066361828405436753859434711483),
  (64, 22494231203842976257163819542144738665827589829718039102608720999482703224431579656991976674830060282335150334496996972867230772952058998592942869812214891142730549810450325960840758460599193170683775328264697688065197310019103405782182743004256127560853783400021663152948801491422555165352883830476389275293403793908577713050622384526326032584994246695704683211988820197688730543871566936489549470650964593362545603118554063626128384546688456174716408976478414158521256862136524829772159820709543006655779346458328986123827813303218955867),
  (64, 4370402723755998590034844770399884005489354121408867581414610442444795214501331365281616851744882071865092834324956176211278881365856194667224755657227898732180188583435524423992989843491180988768431027298867289858094288338852752264504974639479879756328618100039658674462540818287334314487078420543797595933367118851545068789950346172912253763184528236207839002932183377410755891352393104365014994554216770984596338811731139428483705679919870323795057785354077384823029354029555740101024201454414393406427540428680666176682799121882548871),
  (64, 237399361395851506603347551776988108954328204579094512957990673707456984315891310575613650358367907882617933717415308936827286958759349407944968776600902549169848044164871398137685667934587107246278304424215268785648128720658795781086361951201836165076140414519809871649619516688462137425993624012077251178130817108071217342831656220031992848355722743235342693539045105725042662170466516068604845530215024972474906936687642648235481587849889220154798122668413618146269815448508421012487971783122060478895722353330366942315861203436924137878),
  (64, 13223766678300351052518193685535297758959000737087207566120197399675717674961945549759667188717410497052974941421023680233714568745381086718830400999438584498725867178314306522513337197621404995909706786154437961830217098951320959404235739096505019126497373958814412674012110141115149911053254123288875364131534626628668231336446010442584985039365396863031205318914205784423872055005288112449362545319461804323962416361718663153888869491336814160560698099705543025458143163555114237970919406636014622874173880653095417777528776317537354035)
]
private theorem h_lo_10 : checkLoAnchors 22265 loChunk10 = true := rfl
private theorem h_hi_10 : checkHiAnchors 22202 hiChunk10 = true := rfl
private theorem h_blk_10 : checkChunkBlocks loChunk10 hiChunk10 blkChunk10 = true := rfl
private theorem h_span_10 : chunkSpan blkChunk10 = 896 := rfl

private def loChunk11 : List ℕ := [42265063, 42469325, 42674008, 42879112, 43084636, 43290581, 43496945, 43703729, 43910932, 44118554, 44326594, 44535053, 44743930, 44953225, 45162938]
private def hiChunk11 : List ℕ := [42064065, 42267911, 42472177, 42676865, 42881974, 43087503, 43293452, 43499821, 43706610, 43913818, 44121444, 44329490, 44537954, 44746835, 44956135]
private def blkChunk11 : List (ℕ × ℕ) := [
  (64, 9133066032139640453395378049200297312633948566728683043740529988503140023883018331741431534157524049044965892301555231309894995885733180731100725962846583318098428564715219479212139750095580825609869106010479815458000882692641003800005658834800614632752470934577063407314724423566849594032198592407116521873784753945884313250193583056591599884959165169684162364801761039783722234028533477319135438637681457705182475812565051672617057681760490159847635204039011687302223846259899376626296761763921716871991208172493826566995499768319641052),
  (64, 21813661965298755867248667261626384543337106584402096491145288992297920702005020112542368199992763705544005400417457191973086328633901055059715106682638750966274176389244043944704795424768585768728554623349921398631583501340924366519668185404889029376909828335388146640977593097082572864628198614188903652818985133688413531240252862874278567466707956745793969720382148345792945999127916825865122576822395236754427868278730650998266849987448761967315411141699670360587482949581344809727443897483748086923622626908715513235391221294430619204),
  (64, 235491820649943095998792784400190109455247588054407794641278682165897891696620581234767217730946795430809819982953067815740464966349528752059776500447848709518840758894065576555234920169774642084381848321827595800042467755429069730439683665444021410780166425579222820813860858611127720850909088993847996176967974587945572393874072752894775890792555220396924037771203760651852317432515026853078528153288010646442136887468188424714134337714877337600356238051728575956588606073824955547463446460246670715081294722157106563352055925238564795361),
  (64, 235499592468581673514770944074327631997295248477628641323883780882800618336759978807146419829995123784882308597346635074852905611882463895167236933024282891928221104084110880136157034857024510017063176050673932072008416426272529581679737057435524099464950567520333392802990227605238603265387759509741051616521308442311778180632521194273753010962479848652353298650235434202668129380145430753254596393312485179468864776406028510228620013028922079956827125450340356225206335475591332818997984195074585237064107027087915945910036005592701866369),
  (64, 74596979590736453413665719233609928524685440634728987471943681776031662358746320282985331419865728746702874590056710059124250383946463816889717405040554321681784802044392427457468857581229953640184439253785114777844984597122970611231713804129979914966293381890600811827695473112884495813137195522297470355137393659739968795803819164479474080709370390809649425593884356373574037187681089163854142650398637859150794728831551357203996995497063037791129797408977450498360974569283622979380765349719837220499883187412388542810001068108316837),
  (64, 87287760539878901945667799910102317468885432417914566264436730959567529082023663800980665885348336398599021298130618255510238645236915715531401928834738770259036579081750322506644531122317127892381787264133233506545748451822253862509567850897962049719243854558201780190147495541055102506773139942616891226165485735558295199503196344967062268599560963423120907126482147997089052098186860672853783488901514670300131372920555911005037004444689393014513292776867545107723976018688265543403316695633778629061316605282358068848549496224412143972),
  (64, 13634350344071716245859767807712671805646776408708406749169197178066743449180521035308584870656344905742178529103901429607751997772120907385838875655934597170037394262773101616752661086634389979020636263663848869505562276258933292485346953167758358130087219768524160387590580259346693150640311694902997547064214790541119940564549308377649816521315374475186525943526740222884602377936211434678544006587195068597783014712733004109533970834587785636266391822300441950106678613437445393280950188821288403194349574869193932424327937348465723900),
  (64, 21814838122327887221337390697900975892761555855074821240521229933606545059349500956571085306115446766847670740809226724156132976299411286154024061684811638874681936385504931921067538808274119048139832650691004952113456959801928402534443627370262110456812704127588121921252368530903595006035214614558679647843777386086742005361187905000940952484334008037532522623141897728342870011588384662187273188166805086154541077734893813959851463839399176357049301528455421587488801612075313654747272879398289735941657370418697249428888198964388182520),
  (64, 13764339085599481220910290249355649175590368423027289789215754496291896128018829486023059852434106640024220983256510787085574736822946872428784827633368309515621979898236109600179480836260077190252719263725331709545192502833421423419494282137331130154302359814671808079282259822709994424333117574983677893719853554417661188778556056217769818650536854888164119669681230832847211305068644413773036629345440079242219589144462821445622153319312394086729518230688245560074458256750218911190166780153522678213516881109103813590761892202487612961),
  (64, 358376938382027015662555996060453345357938487547284549962838985886339172811572595581520591991312588152799285291224464471026395857750746654716809505435277351580033613428314844543556516548818692850436510211863089687189021582671207446648435434199754048027567716153962517371700024226257977264659121970624039790081826984547712999959187059317368132413656401063842674979225046955384964476440329156304241604870074724279623296958847836839019242730928283615183952798669040432775118355285513270210167124274548172688705014675781756640014053058552551),
  (64, 9473091608066373942274555133413627148408841814140361018515188883333973001154451759160018985832145302643567345510384815536768279330382836722967668756516259938131165280391633836736115088257431101765999473996564512449191718655611455988106642587365359467134933633236418743198298255212761506614663324618929265847854348729583675351208688502825855696910281277436162646108294877990996056163829574273708316091806332391107929818831486056867121807947778805288568127759477009634527919120912700995591879210437328143617244913953946473552765188646637887),
  (64, 238009214078082076330532522236935633891832027876454818366590411908572152122708503843735769874409456637748638627245203396641659257769949712008886203101983905422321891747633026956209201048119080693827034068066253350872762526994448061692134346682100369052475529928944828609358570618451775691077799188321774759323795101317853196107027922565239379725536300345132341243160134390616374071532023548475010067983332956368098779846111627329837770408459189241348851459633972201806343266876290954698625061800558637938804488173879221964191521270010546642),
  (64, 43949996792147242674500489609070824840816876279191617468585886591538462457020745589030724952645786393555231346415456892440392762886098625804069373897392418716218951758100225051904215478875671207722519077851274187051809544382090788318467463043927239572808726304765503134683811475538702258164328996221981995138067190455549823680214154277413525810267989926907107742200719690402697834109207085307610537743787290273145436569257453941617645413553576516952621651356970679687946031227429020726510409637361688273014166205014726335016846571751035301),
  (64, 236372628175101390300280999592685768601105909536369069104837151809847012636573530343025822885679800660714929743414844056752794700822352807314300373661199678671334864966751331919414821354007526570227768370781446772800016165996746623409432058846207932038571410081133074312458168751066523832270871910356232760018278710623240528631376152544194712070292081930484127835531380090952983585001706918200234395031828644115056653384827523051628959433782533533746604379410289686980852080006263744541923744730592640370715593893904134588447094042251364186)
]
private theorem h_lo_11 : checkLoAnchors 23161 loChunk11 = true := rfl
private theorem h_hi_11 : checkHiAnchors 23098 hiChunk11 = true := rfl
private theorem h_blk_11 : checkChunkBlocks loChunk11 hiChunk11 blkChunk11 = true := rfl
private theorem h_span_11 : chunkSpan blkChunk11 = 896 := rfl

private def loChunk12 : List ℕ := [45162938, 45373068, 45583614, 45794578, 46005958, 46217754, 46429966, 46642594, 46855636, 47069094, 47282967, 47497254, 47711956, 47927071, 48142600]
private def hiChunk12 : List ℕ := [44956135, 45165852, 45375987, 45586538, 45797507, 46008891, 46220692, 46432909, 46645541, 46858589, 47072051, 47285928, 47500220, 47714926, 47930047]
private def blkChunk12 : List (ℕ × ℕ) := [
  (64, 237055456930833947283923287878705318133353412616392910134869476216377398493859214675731104074070038732813050426768781706467457939372484681145570638449750584027940226079772789897923971033816072868786230864928479220294481002994531004172456247692631612179079545787482934901845359175945128214420027967746278571846584318762832987434608396599971825236079195351571800019603488024995249118217788644575054555198775394348051529644851129037327348273672629592276501317747757404606330999787963566189424849891787225957598221091282155082868793280536316169),
  (64, 78500919994766419425877593403338613756171460431714827736603432190596070954429717061385329474808084445949975662923923781357510856347148837997019561864922967681780889567281357471425377803433597707560688936582234989123280448815140195016068984916399389864768987560932914522385651598985495112949788537745265786365898223586445717781764937566617377927341284169915022562345796702396293831625614948143605051621504253204797585163754610054726214721171529865350085604256124298323228688617809893141493094016323329551520293180102504220296626041971084025),
  (64, 8735245783656803896453138929794492135621754224809945295832306584084113680660576440785635268440972790797262648248046063896110059029207724160555287204471403833814074519338184527550408437045713505424340205701381611904271118866323237386691302942736849733579272716458366016150818018291369976716036104317072435357091406679060146175841194496964662992047296521800149102906605200851988460169154828746809488730092956826504465854457456161346684851094090098783648598557494799942229550519362669027111040885842245892691424512705537132901183092412711181),
  (64, 236579045934556903415129934389853878547454215413345040037133094110814653241451496675223826843772270511477112223136223921765768109438231133467656598720426032103869191628257655560317205579269788242081569970744496686881740184747218916790927265311223042938495500641195998462119852554536386186842622454796814904177905722022280308426998792824078775994886357135727674022977421878917728305266770870509701020314161480264792327752649163592739139379761041521917228125145818300286110673515945365832548203821217671599626657146487916476915804216832624047),
  (64, 237736513457431392016745221849747832856495128903893706419480943523507059006478405137971422435790486796544601964459685377779221063955053339940921501600343344282379681264874266243980446739814178755947766118384931358407097634514111332842467539017730050571642927050509195739505141150127423604717147218143336684759172413777874707140797173471730289258478255960122163610352076072115454130625922754549729946995248674073672105790670181367329495009412906540841044583860900204050724054068217374963728393209424005557535421315196454037972408068364043629),
  (64, 30608920039296997118850242179699153729518011446935517929470382976861933703227309058387959551353672106326805218741609171846494385505978397348401258385718683807740428585488199684422109637443166258759580937661010600559583751270427530982222260696503625835815747920768915242134851451357561817006020075585823586791308161185903343981615431887209664431746695952282168251725074978389966422081531954606725281521673848782313117407785917904041315888467716434650983743238357444696078671443919124124016707768099411338306648458572843544168390823084493621),
  (64, 90655610988258458484639777076117896020985091209309279885032078732576496444877383147735149082840022139234379638111514207764508016133544921846470276991964170816409480370433560059344899282348072080261591146719412777126776873190427582561295174431976565168268784993038031144918405229757981608172045413018355479091347482522354968140796212102309529757977517210397266606235550315326821990024821827413052439467854107536060339324767447028730394990120783330108450861065862957772925217739440436305790997734621429178201417335981822011279452034761277),
  (64, 8927690775954168833438079426716566020022793833685480106961113634894643556809754155162706694612433909831276744167337697184442827227231070738708143209984078691774747706261349639400508234801931818240911835507056843643509674907357089556902509420344656963761033914724757706727372961560468357636565613133964990572330775780022975493804925605572388003020792241488479974765252472538342943703476223371020882874528391310877095766750560876264317152993298748068736180411522956841892527990454575423194724645093254907565876253394191623652821391495594617),
  (64, 237735276190575180518453758007596948873310988049612292165702060210911657242382844698467429603386140285327130603623752704505008825843337646659366487843105115326365761607625850891336101195033548865643406364415046430960005629347665629287346854553159495474146942353409148850528075370884382956042063191937196016303810993824790554181777147659897997255237683607153088590541000342288427173428879556277231063299068513395216238354365207736121903451773785312189299208720368089501642295519013023076026716507144095010944321484810003481004992199578159037),
  (64, 111066406341100953896518016581447784623323414946892987645480469614657846636742931268814374275220869080773531366821341656477636431983696436148917665631209574207880468001401914267643873979331353522865592579021964456576425833044231213281835645977201877648836220269359831363949206670740815948936583175525581350437192263694172217207877678763185709305721092716563617344032935267142259667281919529328543082779576831609256532063147383947424443103749851208565381660707138368650488324949278647142428677690102256211357782400232142285660295398207199787),
  (64, 4635225960420863801193041941250596286669450403222910674387155646005627721977610339267835731520160724835343503467282080325234117244626606284752203011608355555500974588148214160682984450437623459744713701809976559429197736039198904284871119911024459520597754792276568692684363828510949204114850044871419790782075753862664641744927650427506416836999611944488081004843196787024185622556216630655603478932878738208864754576271489961408695449204371193123143558916293084100432322780754186644344491543998409864951030471471424148762079364206777962),
  (64, 237669215239451257855670532373852232079818697666226467573348634030319611224678113373531754990971479207080516950893820490109121762463792252643726689712007644391761579356490067294827312863639921221853274469091457966870568683906298629043083550383321428185290937701380667024007890448877029357323936216622614467364356034902572280861420874700627041719187536518334354109369413784209448884417077952186840193530377167837964225625347810168905246346821099840516937245084039490571176481258001952356944857259855716000839857617837578185952349034305948347),
  (64, 235828907493536223463396656311229626924683796993636602753288971623318548206201684442072077143266851041328503449194415406273416707997943791748090664810547858887079347617782162669910377608767255957896144049071580887464375156702175872410667013777345528083938378250313452648142023352322719882344978067999312737104572587914903943771594922138067046193431591044777392947734477248882843696425599580802736783233402309388698559037238435840000542288206248912986027072372440470700147912641604959136308664776187018084352627495347244668271854769185777197),
  (64, 8926988153128218939592195982274326569995194743693027004055929559153156568814879456497084967022225446360689326512069947932018614561872949695206820266764050568144765283291499467411836716815943484506100184148687360239828676412667532609003105570907246399307996255237346788157905963062542840422854131704512995550888742298808663470899721696731709997280339437038018832172773235393995259621932643190184753312587678935297024728896128662831012161773112805617060751463728579404700018819950845544816174314474804800595836382303133359430777066244551394)
]
private theorem h_lo_12 : checkLoAnchors 24057 loChunk12 = true := rfl
private theorem h_hi_12 : checkHiAnchors 23994 hiChunk12 = true := rfl
private theorem h_blk_12 : checkChunkBlocks loChunk12 hiChunk12 blkChunk12 = true := rfl
private theorem h_span_12 : chunkSpan blkChunk12 = 896 := rfl

private def loChunk13 : List ℕ := [48142600, 48358543, 48574899, 48791667, 49008848, 49226442, 49444448, 49662865, 49881694, 50100935, 50320586, 50540649, 50761121, 50982004, 51203297]
private def hiChunk13 : List ℕ := [47930047, 48145580, 48361527, 48577888, 48794661, 49011847, 49229445, 49447455, 49665877, 49884711, 50103956, 50323612, 50543679, 50764156, 50985044]
private def blkChunk13 : List (ℕ × ℕ) := [
  (64, 237258780268720887124866608344922374696282622502333956854473657713769803636716243016791251904345583317368679615513065911097221707096226739135203218234465062764932896312014068194429317169824543726420736331791453217052026625407820572239007013420999846217098045746417174501024151388477801301926709788171019969710197936311223458185126924840234982570891577235990325006658798893618682038996554223198434983508993199428703469815600202724678461829662803620437561233198852661958836940991512176159482510399354963437543982727578117050696576914404947321),
  (64, 17522427110857374060459742305517976006857138979381918648658780384367705262325576137865727767441266002227633534935923953291786135125185477640983195593530060351674615836779531131159601538870388005280786396373322255332996490696852529868050539095473279921243425242645420519999572374364306933790704510119303053956579456673104831823836810940194708423786907689874493109982223739494731924366179833655893320230196206682368654790164806237549417593445925004194450009725783180985648005050742489039492757100881622354058152278797512784144878151675873266),
  (64, 57034339551487722634934180580333407450271842000031312410246238112547292500786661015655391389082315612377974029158522618477865963875959566662946120406389970655601167925208879123722517862986280684004433928436697302132499340474669485052634701361453040241337483177207462406204787245488947356115034173579998657186084384483046197235165616923652857410819430285013233089526224908839411841862390213441898929071435255938387709643778478374536330217040124753255082624794090810561451926256677192205471578206133093395955107160521761709899115404394563800),
  (64, 4391323435244916769289372129876440529465086984861511278448118250292215945627705876510230414594169675752286137588097786575578556099605503178343804582818568355097177031512688775370398808336743332713943849801813213416729845993527261549537141929915752312429430165435213574800971549846562090781310366739721058655933440128224912749189942915121651161746106404879455819043948162394086876974372822192465900462226529816151895619004301572672006784299449209855887056750470159387566861108632170387629063256304381935814969748175467636707028430872839838),
  (64, 26239595679705603602081587246745804974925088726639434541081138557579125376369171736140150423753714655013534751714204150107998483605536700759463216446535200987069905720944080067735452849053377946066514026829610473710566674938278390192204694107716389700831448802865974272304340796357664344801684641678834337274037535817857858614735865980949858281941958563810540816040185065028631348717612605766880717478147055319178884007011936202264850327626643724689914694468675662934516053226555847590595903846104593986053009348987970648795930354373366321),
  (64, 39316628638961270447250190309559154185545995542360521916576397671457346816707518281959195176342878859380500360433604437906544409861220531806169869986937998023409334269142664552879605088880201347256876389172808501069709541420015299494534271850477953769061567855803081809812474509772515062775239279051747989169886960336211636760326160666436942356828689971850733618493456741415911862788086974954095375506774646603299981877101540998335293264603901470623296231949044477744479081659662112717685411463299782153277033924700489362319597045201503449),
  (64, 22283223523418402506361535859703018206857109719618490231676053302473506516987537817586526978700508399801095946750560249019357078727502092035937777652961939117449465232397122603576578034049516844090801157946477358408946443090600223032383213387800746493532083702674602940153875435776699742412285084555946347539565254607549831931453055668811771360852178640274925471490132869044103385047859179260193150683449502257246706718521083949923676525402880254831424962974690229917353766260567914839426963003227778638320645879683659993207196586025686945),
  (64, 4375897410745599164150353824796995246347179484163311679741432273383134251456735228345011900145768889460427886386718050142004208215965459867940247053375220383346515714468056234888057510129773009280537971488921626481939921986321561965599675182717600696420125208662380989285897177019782203413572196154542142746916625469473716547464294410652175926054528648743993419608473215726052560042319920993892849136400113350950472241860582370410883914853768483532796815811016873652111720010300009223012962009374708853005438518979790214475694389170997994),
  (64, 4498169261622291090018678440043474955154693345719282938345283442797875718635416977584881127408515131167739991552097926845046568890551068136874226519584526899194536679354845391455780166664740282140950695442437212604870720770579199400069872347391856242157162537851544307664802398344718114550503942543299131925068427030322811257893432069380049776623232575208048555688050368691757426271293292549724910824919001875216991906178287272806706512606876896558790251609785480150161622583032887465218730749730455145476040722339945009883693420636539839),
  (64, 414353514484643166945857396581886212128923778570289676324772346666903605863612828693694308156816636669301005499594837366403021691453542176813510580341354515429101820844664341090494542580101262249278704890333600664577185531123964580863597482868562607888154428081994810599145073722892781350844778583673947938117566072787790273476643626458960962890968166330062369511384622514421337434908394910713630782423353463984703963977636157029954575878954685592499136670919262119650874664925599655882807588030643031019449554156807425335105461137049118),
  (64, 4704234651422410709289578380220482808875929439358665801765604841328714319834789578482202436941494665046172011133506987715614676776007585804557506905760351605053208326206653631865884767181661572500652782631453236663504426510405887491434172048972301636229776224289317621339692715445516644540897164958816787171897035683405163459735761559032105132864923669935529883254529658037066156597738293118642316552703306602974384736913121166365440459356184478410946622019879663367264860854373788136295252724912851156807400854355021933638550401003159987),
  (64, 237053781438424694757709130785590822988819317213109066449924085461076434107170072941520935997566544748466110944776282943000509398658522087489486265480869857917349682475004473029393049686067683606560784818805685113698143981475215549425552698674387978001028351278363534608078788198599314163363339766745934672566337374728655522691130497907635862187312009464591973746779599117349813704020845310863224898632049739391271765825500427530687250310028810935524017640768877722263881262002945702533098490347911076917442283907211475472689270503030391854),
  (64, 238078402608500342721956207694953242810087725189866335633503457920258499671868062556651276314781816902652192933041037731423755674732062671194131461470293979780431550411676368561386951338211754035698066743929427436529560426812350881564192883046235290552856038441433620521496254232320141272560497053887688116977374391487858469393794705009521758727683792093437133216006377292459769133636100691193945686483720450925138174460499635263305024074256932469251878101532173838095601780116704744295214944120054500053265157027172145008262960275324603200),
  (48, 1038963784950614066410154408812616362777968610119765744159846506054868128762581163102882843945948350086556851153620178845800891613336607996950167397771742580929515603111273427008700744963014029133302536283540205961951527495492069173207528739877136671559349958056287078966834927339530684968744046839859230639918339302104620063246505014319134830855960906717179259366058201862384438305834488679233772065165)
]
private theorem h_lo_13 : checkLoAnchors 24953 loChunk13 = true := rfl
private theorem h_hi_13 : checkHiAnchors 24890 hiChunk13 = true := rfl
private theorem h_blk_13 : checkChunkBlocks loChunk13 hiChunk13 blkChunk13 = true := rfl
private theorem h_span_13 : chunkSpan blkChunk13 = 880 := rfl
end A143935H2

theorem OMA.solution : OMA.R_oeis_a143935_R1_H1_R1_H3_R1.H2 := by
  intro n hn1 hn2
  if h0 : n < 14201 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk0 A143935H2.loChunk0 A143935H2.hiChunk0 13305 (by omega) A143935H2.h_lo_0 A143935H2.h_hi_0 A143935H2.h_blk_0 n (by omega) (by rw [A143935H2.h_span_0]; omega)
  else
  if h1 : n < 15097 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk1 A143935H2.loChunk1 A143935H2.hiChunk1 14201 (by omega) A143935H2.h_lo_1 A143935H2.h_hi_1 A143935H2.h_blk_1 n (by omega) (by rw [A143935H2.h_span_1]; omega)
  else
  if h2 : n < 15993 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk2 A143935H2.loChunk2 A143935H2.hiChunk2 15097 (by omega) A143935H2.h_lo_2 A143935H2.h_hi_2 A143935H2.h_blk_2 n (by omega) (by rw [A143935H2.h_span_2]; omega)
  else
  if h3 : n < 16889 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk3 A143935H2.loChunk3 A143935H2.hiChunk3 15993 (by omega) A143935H2.h_lo_3 A143935H2.h_hi_3 A143935H2.h_blk_3 n (by omega) (by rw [A143935H2.h_span_3]; omega)
  else
  if h4 : n < 17785 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk4 A143935H2.loChunk4 A143935H2.hiChunk4 16889 (by omega) A143935H2.h_lo_4 A143935H2.h_hi_4 A143935H2.h_blk_4 n (by omega) (by rw [A143935H2.h_span_4]; omega)
  else
  if h5 : n < 18681 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk5 A143935H2.loChunk5 A143935H2.hiChunk5 17785 (by omega) A143935H2.h_lo_5 A143935H2.h_hi_5 A143935H2.h_blk_5 n (by omega) (by rw [A143935H2.h_span_5]; omega)
  else
  if h6 : n < 19577 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk6 A143935H2.loChunk6 A143935H2.hiChunk6 18681 (by omega) A143935H2.h_lo_6 A143935H2.h_hi_6 A143935H2.h_blk_6 n (by omega) (by rw [A143935H2.h_span_6]; omega)
  else
  if h7 : n < 20473 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk7 A143935H2.loChunk7 A143935H2.hiChunk7 19577 (by omega) A143935H2.h_lo_7 A143935H2.h_hi_7 A143935H2.h_blk_7 n (by omega) (by rw [A143935H2.h_span_7]; omega)
  else
  if h8 : n < 21369 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk8 A143935H2.loChunk8 A143935H2.hiChunk8 20473 (by omega) A143935H2.h_lo_8 A143935H2.h_hi_8 A143935H2.h_blk_8 n (by omega) (by rw [A143935H2.h_span_8]; omega)
  else
  if h9 : n < 22265 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk9 A143935H2.loChunk9 A143935H2.hiChunk9 21369 (by omega) A143935H2.h_lo_9 A143935H2.h_hi_9 A143935H2.h_blk_9 n (by omega) (by rw [A143935H2.h_span_9]; omega)
  else
  if h10 : n < 23161 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk10 A143935H2.loChunk10 A143935H2.hiChunk10 22265 (by omega) A143935H2.h_lo_10 A143935H2.h_hi_10 A143935H2.h_blk_10 n (by omega) (by rw [A143935H2.h_span_10]; omega)
  else
  if h11 : n < 24057 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk11 A143935H2.loChunk11 A143935H2.hiChunk11 23161 (by omega) A143935H2.h_lo_11 A143935H2.h_hi_11 A143935H2.h_blk_11 n (by omega) (by rw [A143935H2.h_span_11]; omega)
  else
  if h12 : n < 24953 then
    exact A143935H2.checkChunk_sound A143935H2.blkChunk12 A143935H2.loChunk12 A143935H2.hiChunk12 24057 (by omega) A143935H2.h_lo_12 A143935H2.h_hi_12 A143935H2.h_blk_12 n (by omega) (by rw [A143935H2.h_span_12]; omega)
  else
    exact A143935H2.checkChunk_sound A143935H2.blkChunk13 A143935H2.loChunk13 A143935H2.hiChunk13 24953 (by omega) A143935H2.h_lo_13 A143935H2.h_hi_13 A143935H2.h_blk_13 n (by omega) (by rw [A143935H2.h_span_13]; omega)
