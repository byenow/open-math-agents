import OMAReductions.R_oeis_a156642_R1_H2_R1

-- Step oeis-a156642.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a156642.R1.H2.R1
-- Credit: @byenow

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

private lemma mem_smallPrimes {p : ℕ} (hp : p.Prime) (hle : p ≤ 42) : p ∈ smallPrimes := by
  have : ∀ k ≤ 42, k.Prime → k ∈ smallPrimes := by decide
  exact this p hle hp

private def isPrimeLt1849 (m : ℕ) : Bool :=
  decide (2 ≤ m) && decide (m < 1849) && smallPrimes.all fun d => decide (m ≤ d) || (m % d != 0)

private lemma prime_of_isPrimeLt1849 {m : ℕ} (h : isPrimeLt1849 m = true) : m.Prime := by
  simp only [isPrimeLt1849, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨hm2, hm1849⟩, hdiv⟩
  by_contra hnp
  have hmin_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hmin_sq : m.minFac * m.minFac ≤ m := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hmin_le : m.minFac ≤ 42 := by nlinarith
  have hmin_lt : m.minFac < m := by nlinarith [hmin_prime.two_le]
  have hmem := mem_smallPrimes hmin_prime hmin_le
  rcases hdiv m.minFac hmem with hle | hndvd
  · omega
  · exact hndvd (Nat.mod_eq_zero_of_dvd hmin_dvd)

private def wit : List ℕ := [
  19, 23, 43, 31, 59, 3, 7, 3, 7, 11, 23, 19, 23, 71, 3,
  7, 11, 43, 19, 3, 3, 7, 3, 7, 11, 3, 3, 7, 11, 3,
  7, 3, 7, 11, 23, 19, 23, 47, 31, 43, 47, 3, 7, 11, 79,
  19, 23, 67, 31, 3, 7, 11, 47, 19, 23, 3, 3, 7, 11, 3,
  7, 3, 3, 7, 3, 7, 11, 3, 7, 11, 3, 3, 7, 11, 3,
  7, 11, 3, 7, 11, 3, 7, 3, 7, 11, 3, 7, 11, 47, 3,
  7, 3, 3, 7, 3, 3, 7, 11, 19, 19, 23, 3, 7, 11, 3,
  7, 3, 7, 11, 23, 19, 23, 47, 31, 43, 3, 3, 7, 11, 19,
  19, 23, 31, 31, 3, 7, 11, 47, 19, 23, 3, 7, 11, 71, 19,
  23, 3, 7, 11, 3, 7, 11, 107, 19, 23, 3, 3, 7, 11, 19
]

private def checkAll : Bool :=
  (List.range 150).all fun i =>
    let n := 301 + i
    let p := wit.getD i 0
    let q := 4 * n + 2 - p
    decide (p ≤ 4 * n + 2) && (p % 4 == 3) && (q % 4 == 3) &&
      isPrimeLt1849 p && isPrimeLt1849 q

private lemma checkAll_true : checkAll = true := by decide

theorem OMA.solution : OMA.R_oeis_a156642_R1_H2_R1.H1 := by
  intro n h1 h2
  have hi : n - 301 < 150 := by omega
  have hok := List.all_eq_true.mp checkAll_true (n - 301) (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  set p := wit.getD (n - 301) 0
  have hn : 301 + (n - 301) = n := by omega
  rw [hn] at hok
  refine ⟨p, 4 * n + 2 - p, prime_of_isPrimeLt1849 hok.1.2, prime_of_isPrimeLt1849 hok.2,
    hok.1.1.1.2, hok.1.1.2, by omega⟩
