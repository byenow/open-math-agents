import OMAReductions.R_Erdos273_erdos_273_R1

/-!
# Proof of `OMA.R_Erdos273_erdos_273_R1.H1`

Constructs a `StrictCoveringSystem ℤ` with moduli `Ideal.span {↑(p - 1)}` for primes `p ∈ P`
(`p ≥ 5`) from a finite residue-covering family modulo `P.lcm (fun p => p - 1)`.
-/

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1.H1 := by
  rintro ⟨P, a, -, hP, hcov⟩
  refine ⟨{
    ι := {p : ℕ // p ∈ P}
    residue := fun i => (a i.1 : ℤ)
    moduli := fun i => Ideal.span {((i.1 - 1 : ℕ) : ℤ)}
    unionCovers := ?_
    ne_bot := ?_
    ne_top := ?_
    injective_moduli := ?_
  }, ?_⟩
  · ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    set L : ℕ := P.lcm (fun p => p - 1)
    have hL_pos : 0 < L := by
      refine Nat.pos_of_ne_zero ?_
      rw [Finset.lcm_ne_zero_iff]
      intro p hp
      have := (hP p hp).2
      omega
    have hL_zpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL_pos
    set n : ℕ := (z % (L : ℤ)).toNat
    have hrem_nonneg : 0 ≤ z % (L : ℤ) := Int.emod_nonneg z (ne_of_gt hL_zpos)
    have hrem_lt : z % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos z hL_zpos
    have hn_cast : (n : ℤ) = z % (L : ℤ) := Int.toNat_of_nonneg hrem_nonneg
    have hn_lt : n < L := by omega
    obtain ⟨p, hp, hmod⟩ := hcov n hn_lt
    refine ⟨⟨p, hp⟩, (a p : ℤ), rfl, z - (a p : ℤ), ?_, by ring⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    obtain ⟨k, hk⟩ := Finset.dvd_lcm (f := fun p => p - 1) hp
    set q : ℤ := z / (L : ℤ)
    refine ⟨(k : ℤ) * q + ((n / (p - 1) : ℕ) : ℤ) - ((a p / (p - 1) : ℕ) : ℤ), ?_⟩
    dsimp only
    have hz : (L : ℤ) * q + (n : ℤ) = z := by
      rw [hn_cast, Int.mul_ediv_add_emod]
    have hL_eq : (L : ℤ) = ((p - 1 : ℕ) : ℤ) * (k : ℤ) := by exact_mod_cast hk
    have hn_div :
        (n : ℤ) = ((p - 1 : ℕ) : ℤ) * ((n / (p - 1) : ℕ) : ℤ) + ((n % (p - 1) : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod n (p - 1)).symm
    have ha_div :
        (a p : ℤ) = ((p - 1 : ℕ) : ℤ) * ((a p / (p - 1) : ℕ) : ℤ) + ((a p % (p - 1) : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (a p) (p - 1)).symm
    have hmod_z : ((n % (p - 1) : ℕ) : ℤ) = ((a p % (p - 1) : ℕ) : ℤ) := by exact_mod_cast hmod
    rw [← hz, hL_eq, hn_div, ha_div, hmod_z]
    ring
  · intro i
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    have := (hP i.1 i.2).2
    omega
  · intro i
    rw [ne_eq, Ideal.span_singleton_eq_top, Int.isUnit_iff]
    have := (hP i.1 i.2).2
    omega
  · intro i j hij
    rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at hij
    simp only [Int.natAbs_natCast] at hij
    have hi := (hP i.1 i.2).2
    have hj := (hP j.1 j.2).2
    exact Subtype.ext (by omega)
  · intro i
    exact ⟨i.1, (hP i.1 i.2).1, (hP i.1 i.2).2, rfl⟩
