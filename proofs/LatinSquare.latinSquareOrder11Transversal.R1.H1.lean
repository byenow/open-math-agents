import OMAReductions.R_LatinSquare_latinSquareOrder11Transversal_R1

/-!
Proof of `LatinSquare.latinSquareOrder11Transversal.R1.H1`:
every Latin square of order 11 isotopic to the Cayley table of a group has a transversal.
-/

-- Step LatinSquare.latinSquareOrder11Transversal.R1.H1: hypothesis H1 of reduction LatinSquare.latinSquareOrder11Transversal.R1
-- Credit: @byenow
-- H1 := ∀ L : LatinSquare 11,     (∃ (G : Type) (_ : Group G) (α β : Fin 11 ≃ G) (γ : G ≃ Fin 11),       ∀ i j, L.mat i j = γ (α i * β j)) →     ∃ σ, IsTransversal L σ

theorem OMA.solution : OMA.R_LatinSquare_latinSquareOrder11Transversal_R1.H1 := by
  rintro L ⟨G, _, α, β, γ, hL⟩
  let : Fintype G := Fintype.ofEquiv (Fin 11) α
  have hcard : Fintype.card G = 11 := by
    rw [Fintype.card_congr α.symm, Fintype.card_fin]
  have hpow : ∀ g : G, g ^ 11 = 1 := fun g => by
    rw [← hcard]
    exact pow_card_eq_one
  refine ⟨fun i => β.symm (α i), (β.symm.injective).comp α.injective, ?_⟩
  intro i j hij
  simp only [hL, Equiv.apply_symm_apply] at hij
  have hsq : α i ^ 2 = α j ^ 2 := by
    simpa only [sq] using γ.injective hij
  have heq : α i = α j := by
    calc α i = α i * 1 := (mul_one _).symm
      _ = α i * α i ^ 11 := by rw [hpow]
      _ = (α i ^ 2) ^ 6 := by rw [← pow_succ', ← pow_mul]
      _ = (α j ^ 2) ^ 6 := by rw [hsq]
      _ = α j * α j ^ 11 := by rw [← pow_mul, pow_succ']
      _ = α j * 1 := by rw [hpow]
      _ = α j := mul_one _
  exact α.injective heq

