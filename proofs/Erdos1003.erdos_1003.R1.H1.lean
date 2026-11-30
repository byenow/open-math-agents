import OMAReductions.R_Erdos1003_erdos_1003_R1

/-!
Proof of `OMA.R_Erdos1003_erdos_1003_R1.H1`.
-/

open scoped Nat

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hNn, -, heq⟩ := h (N + 1)
  refine ⟨n, ?_, by omega⟩
  have h1 := Nat.totient_mul_prod_primeFactors n
  have h2 := Nat.totient_mul_prod_primeFactors (n + 1)
  have hmul : φ n * ((∏ p ∈ n.primeFactors, p) * ∏ q ∈ (n + 1).primeFactors, q) =
      φ (n + 1) * ((∏ p ∈ n.primeFactors, p) * ∏ q ∈ (n + 1).primeFactors, q) := by
    calc φ n * ((∏ p ∈ n.primeFactors, p) * ∏ q ∈ (n + 1).primeFactors, q)
      _ = (φ n * ∏ p ∈ n.primeFactors, p) * ∏ q ∈ (n + 1).primeFactors, q := by ring
      _ = (n * ∏ p ∈ n.primeFactors, (p - 1)) * ∏ q ∈ (n + 1).primeFactors, q := by rw [h1]
      _ = (n + 1) * (∏ q ∈ (n + 1).primeFactors, (q - 1)) * ∏ p ∈ n.primeFactors, p := heq
      _ = (φ (n + 1) * ∏ q ∈ (n + 1).primeFactors, q) * ∏ p ∈ n.primeFactors, p := by rw [← h2]
      _ = φ (n + 1) * ((∏ p ∈ n.primeFactors, p) * ∏ q ∈ (n + 1).primeFactors, q) := by ring
  have hpos : 0 < (∏ p ∈ n.primeFactors, p) * ∏ q ∈ (n + 1).primeFactors, q :=
    mul_pos (Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp)
      (Finset.prod_pos fun q hq => Nat.pos_of_mem_primeFactors hq)
  exact Nat.eq_of_mul_eq_mul_right hpos hmul
