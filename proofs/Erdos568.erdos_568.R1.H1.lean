import OMAReductions.R_Erdos568_erdos_568_R1

open SimpleGraph Finset

namespace OMA568H1

/-- Off-diagonal classical Ramsey via the FormalConjectures Diagonal API. -/
lemma forcesClique (k l : ℕ) :
    ∀ G : SimpleGraph (Fin ((l + k).choose l)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  classical
  intro G hG
  let c (s : Finset (Fin ((l + k).choose l))) : Bool := decide (G.IsClique (s : Set _))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose l k c univ (by simp)
    with ⟨s, _, hs, hm⟩ | ⟨s, _, hs, hm⟩
  · apply hG.2 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (insert_subset hx (singleton_subset_iff.mpr hy)) (card_pair hxy)
    have hn : ¬ G.Adj x y := by simpa [c, hxy] using hc
    exact (G.compl_adj x y).2 ⟨hxy, hn⟩
  · apply hG.1 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (insert_subset hx (singleton_subset_iff.mpr hy)) (card_pair hxy)
    simpa [c, hxy] using hc

lemma forcesClique_mono {n m k l : ℕ} (hnm : n ≤ m)
    (hn : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)) :
    ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  intro G hG
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H := G.comap e
  let f : H ↪g G := Embedding.comap e G
  exact hn H ⟨hG.1.comap f.isContained, hG.2.comap f.complEquiv.isContained⟩

/-- Any finite graph is contained in the complete graph on Fin (card). -/
lemma le_complete {α : Type*} [Fintype α] (G : SimpleGraph α) :
    G.IsContained (completeGraph (Fin (Fintype.card α))) :=
  ⟨⟨⟨Fintype.equivFin α, fun {u v} h => by
      simpa [completeGraph, top_adj] using (Fintype.equivFin α).injective.ne h.ne⟩,
    (Fintype.equivFin α).injective⟩⟩

/-- The defining Ramsey set of graphRamsey is nonempty. -/
lemma ramsey_finite {α β : Type*} [Fintype α] [Fintype β] (G : SimpleGraph α)
    (H : SimpleGraph β) :
    ∃ N, ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ := by
  refine ⟨(Fintype.card β + Fintype.card α).choose (Fintype.card β), fun C => ?_⟩
  by_cases hc : C.CliqueFree (Fintype.card α)
  · right
    have hi : ¬ Cᶜ.CliqueFree (Fintype.card β) := fun hi =>
      forcesClique (Fintype.card α) (Fintype.card β) C ⟨hc, hi⟩
    exact (le_complete H).trans ((not_cliqueFree_iff_top_isContained _).mp hi)
  · left
    exact (le_complete G).trans ((not_cliqueFree_iff_top_isContained _).mp hc)

lemma ramsey_up {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) {N M : ℕ}
    (hNM : N ≤ M) (h : ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ) :
    ∀ C : SimpleGraph (Fin M), G.IsContained C ∨ H.IsContained Cᶜ := by
  intro C
  let f : Fin N ↪ Fin M := Fin.castLEEmb hNM
  rcases h (C.comap f) with hG | hH
  · exact Or.inl (hG.trans (Embedding.comap f C).isContained)
  · right
    have hc : (C.comap f)ᶜ = Cᶜ.comap f := by
      ext x y
      simp [compl_adj, comap_adj, f.injective.ne_iff]
    rw [hc] at hH
    exact hH.trans (Embedding.comap f Cᶜ).isContained

lemma ramsey_of_le {α β : Type*} [Fintype α] [Fintype β] (G : SimpleGraph α)
    (H : SimpleGraph β) {M : ℕ} (hle : graphRamsey G H ≤ M) :
    ∀ C : SimpleGraph (Fin M), G.IsContained C ∨ H.IsContained Cᶜ := by
  have hmem : graphRamsey G H ∈
      {n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ} :=
    Nat.sInf_mem (ramsey_finite G H)
  exact ramsey_up G H hle hmem

lemma graphRamsey_le_of {α β : Type*} [Fintype α] [Fintype β] {G : SimpleGraph α}
    {H : SimpleGraph β} {N : ℕ}
    (h : ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ) :
    graphRamsey G H ≤ N :=
  Nat.sInf_le (s := {n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ}) h

lemma contained_iff {α W : Type*} (G : SimpleGraph α) (C : SimpleGraph W) :
    G.IsContained C ↔
      ∃ f : α → W, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v) := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨φ.toHom, φ.injective, fun u v h => φ.toHom.map_adj h⟩
  · rintro ⟨f, hf, hadj⟩
    exact ⟨⟨⟨f, fun {u v} h => hadj u v h⟩, hf⟩⟩

lemma contained_compl_iff {β W : Type*} (H : SimpleGraph β) (C : SimpleGraph W) :
    H.IsContained Cᶜ ↔
      ∃ g : β → W, Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v) := by
  rw [contained_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun u v huv => ?_⟩
    have h' := h u v huv
    rw [compl_adj] at h'
    exact h'.2
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun u v huv => ?_⟩
    rw [compl_adj]
    exact ⟨hg.ne huv.ne, h u v huv⟩

lemma sym2_inj_of_lt {α : Type*} [LinearOrder α] {a b c d : α}
    (hab : a < b) (hcd : c < d) (h : s(a, b) = s(c, d)) : (a, b) = (c, d) := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · subst h1; subst h2
    exact absurd (hab.trans hcd) (lt_irrefl _)

lemma pairs_le_edges {n : ℕ} (H : SimpleGraph (Fin n))
    (inst : DecidablePred fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2) :
    (@filter _ (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2) inst univ).card ≤
      H.edgeSet.ncard := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  apply card_le_card_of_injOn (fun p : Fin n × Fin n => s(p.1, p.2))
  · intro p hp
    have hp' := (mem_filter.1 hp).2
    exact mem_edgeFinset.2 ((mem_edgeSet H).2 hp'.2)
  · intro p hp q hq hpq
    have hp' := (mem_filter.1 hp).2
    have hq' := (mem_filter.1 hq).2
    exact sym2_inj_of_lt hp'.1 hq'.1 hpq

theorem solution_main : OMA.R_Erdos568_erdos_568_R1.H1 := by
  intro h2 V _ G ⟨c₁, hc₁, htree⟩ ⟨c₂, hc₂, hclique⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have toF : ∀ {N : ℕ} (C : SimpleGraph (Fin N)), G.IsContained C →
      ∃ f : Fin (Fintype.card V) → Fin N, Function.Injective f ∧
        ∀ u v, G'.Adj u v → C.Adj (f u) (f v) := by
    intro N C ⟨φ⟩
    refine ⟨fun i => φ (e.symm i), φ.injective.comp e.symm.injective, fun u v h => ?_⟩
    exact φ.toHom.map_adj h
  have hyp1 : ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ C : SimpleGraph (Fin (C₁ * n)),
        (∃ f : Fin (Fintype.card V) → Fin (C₁ * n), Function.Injective f ∧
          ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧
          ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v)) := by
    refine ⟨⌈c₁⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc₁).ne', ?_⟩
    intro n T hT C
    have hle : graphRamsey G T ≤ ⌈c₁⌉₊ * n := by
      have h1 := htree n T hT
      have h2 : c₁ * n ≤ (⌈c₁⌉₊ : ℝ) * n :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil c₁) (Nat.cast_nonneg n)
      exact_mod_cast h1.trans h2
    rcases ramsey_of_le G T hle C with hG | hT'
    · exact Or.inl (toF C hG)
    · exact Or.inr ((contained_compl_iff T C).1 hT')
  have hyp2 : ∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin (Fintype.card V) → Fin (C₂ * n ^ 2), Function.Injective f ∧
        ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v) := by
    refine ⟨⌈c₂⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc₂).ne', ?_⟩
    intro n C
    have hle : graphRamsey G (completeGraph (Fin n)) ≤ ⌈c₂⌉₊ * n ^ 2 := by
      have h1 := hclique n
      have h2 : c₂ * (n : ℝ) ^ 2 ≤ (⌈c₂⌉₊ : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil c₂) (by positivity)
      exact_mod_cast h1.trans h2
    rcases ramsey_of_le G (completeGraph (Fin n)) hle C with hG | hK
    · exact Or.inl (toF C hG)
    · obtain ⟨ψ⟩ := hK
      refine Or.inr ⟨univ.map ⟨ψ, ψ.injective⟩, by simp, ?_⟩
      intro u hu v hv huv
      obtain ⟨a, -, rfl⟩ := mem_map.mp hu
      obtain ⟨b, -, rfl⟩ := mem_map.mp hv
      have hab : a ≠ b := fun h => huv (by rw [h])
      have := ψ.toHom.map_adj (show (completeGraph (Fin n)).Adj a b from hab)
      rw [compl_adj] at this
      exact this.2
  obtain ⟨C₀, hC₀, hmain⟩ := h2 (Fintype.card V) G' hyp1 hyp2
  refine ⟨(C₀ : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hC₀), ?_⟩
  intro n H _inst hdeg
  have hiso : ∀ v : Fin n, ∃ w, H.Adj v w := fun v =>
    (H.degree_pos_iff_exists_adj v).mp (hdeg v)
  have key : ∀ m : ℕ,
      (∀ C : SimpleGraph (Fin (C₀ * m)),
        (∃ f : Fin (Fintype.card V) → Fin (C₀ * m), Function.Injective f ∧
          ∀ u v, G'.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₀ * m), Function.Injective g ∧
          ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))) →
      m ≤ H.edgeSet.ncard →
      (graphRamsey G H : ℝ) ≤ (C₀ : ℝ) * H.edgeSet.ncard := by
    intro m hR hm
    have hRS : ∀ C : SimpleGraph (Fin (C₀ * m)), G.IsContained C ∨ H.IsContained Cᶜ := by
      intro C
      rcases hR C with h | h
      · left
        obtain ⟨f, hf, hfa⟩ := h
        refine ⟨⟨⟨fun x => f (e x), fun {u v} huv => hfa _ _ ?_⟩, hf.comp e.injective⟩⟩
        simpa [G'] using huv
      · exact Or.inr ((contained_compl_iff H C).2 h)
    have hle := graphRamsey_le_of hRS
    have hle' : graphRamsey G H ≤ C₀ * H.edgeSet.ncard :=
      hle.trans (Nat.mul_le_mul_left _ hm)
    exact_mod_cast hle'
  exact key _ (hmain n H hiso) (pairs_le_edges H _)

end OMA568H1

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R1.H1 := OMA568H1.solution_main
