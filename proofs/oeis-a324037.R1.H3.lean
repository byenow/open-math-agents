import OMAReductions.R_oeis_a324037_R1

-- Step oeis-a324037.R1.H3: hypothesis H3 of reduction oeis-a324037.R1
-- Credit: @byenow
-- H3 := ∀ n : ℕ, a n = b n

private lemma fs_conj (n : ℕ) :
    OMA.S_oeis_a324037.fs (1 + 2 * n) = 1 + 2 * OMA.S_oeis_a324037.f n := by
  unfold OMA.S_oeis_a324037.fs OMA.S_oeis_a324037.f
  split_ifs <;> omega

private lemma fs_iter_conj (k n : ℕ) :
    OMA.S_oeis_a324037.fs^[k] (1 + 2 * n) = 1 + 2 * OMA.S_oeis_a324037.f^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, fs_conj, ih]

theorem OMA.solution : OMA.R_oeis_a324037_R1.H3 := by
  intro n
  unfold OMA.S_oeis_a324037.a OMA.S_oeis_a324037.b
  congr 1
  ext k
  simp only [Set.mem_setOf_eq, fs_iter_conj]
  omega
