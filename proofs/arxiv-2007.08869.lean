import OMAStatements.S_arxiv_2007_08869

open MvPolynomial OMA.S_arxiv_2007_08869 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main := by
  intro V K _ G x b
  classical
  have L : ∀ (i j : V) (m : V →₀ ℕ), i ≠ j →
      (Finsupp.single i 1 + Finsupp.single j 1 ≤ m ↔ m i ≠ 0 ∧ m j ≠ 0) := by
    intro i j m hij
    constructor
    · intro h
      have h1 := h i
      have h2 := h j
      simp [Finsupp.single_apply, hij, hij.symm] at h1 h2
      omega
    · rintro ⟨h1, h2⟩ k
      by_cases hki : k = i
      · subst hki; simp [Finsupp.single_apply, hij]; omega
      · by_cases hkj : k = j
        · subst hkj; simp [Finsupp.single_apply, hij.symm]; omega
        · simp [Finsupp.single_apply, Ne.symm hki, Ne.symm hkj]
  let S : Set V → Set (V →₀ ℕ) := fun U =>
    {s | ∃ i j, (G.Adj i j ∧ i ∈ U ∧ j ∈ U) ∧ s = Finsupp.single i 1 + Finsupp.single j 1}
  have hE : ∀ U : Set V, edgeIdeal K G U =
      Ideal.span ((fun s => monomial s (1 : K)) '' S U) := by
    intro U
    unfold edgeIdeal
    congr 1
    ext p
    constructor
    · rintro ⟨i, j, h, rfl⟩
      refine ⟨_, ⟨i, j, h, rfl⟩, ?_⟩
      simp [X, monomial_mul]
    · rintro ⟨s, ⟨i, j, h, rfl⟩, rfl⟩
      refine ⟨i, j, h, ?_⟩
      simp [X, monomial_mul]
  have hN : Ideal.span (X '' G.neighborSet x : Set (MvPolynomial V K)) =
      Ideal.span ((fun s => monomial s (1 : K)) '' ((fun i => Finsupp.single i 1) '' G.neighborSet x)) := by
    rw [Set.image_image]; rfl
  rw [hE, hE, hN, ← Ideal.span_union, ← Set.image_union,
    mem_ideal_span_monomial_image, mem_ideal_span_monomial_image, support_mul_X]
  have key : ∀ m : V →₀ ℕ, (∃ s ∈ S Set.univ, s ≤ m + Finsupp.single x 1) ↔
      (∃ s ∈ S (insert x (G.neighborSet x))ᶜ ∪ (fun i => Finsupp.single i 1) '' G.neighborSet x,
        s ≤ m) := by
    intro m
    constructor
    · rintro ⟨s, ⟨i, j, ⟨hadj, -, -⟩, rfl⟩, hs⟩
      rw [L i j _ hadj.ne] at hs
      obtain ⟨hi, hj⟩ := hs
      by_cases hxi : G.Adj x i
      · refine ⟨_, Or.inr ⟨i, hxi, rfl⟩, ?_⟩
        have : m i ≠ 0 := by simpa [Finsupp.single_apply, hxi.ne] using hi
        simpa [Nat.one_le_iff_ne_zero] using this
      by_cases hxj : G.Adj x j
      · refine ⟨_, Or.inr ⟨j, hxj, rfl⟩, ?_⟩
        have : m j ≠ 0 := by simpa [Finsupp.single_apply, hxj.ne] using hj
        simpa [Nat.one_le_iff_ne_zero] using this
      have hix : i ≠ x := by rintro rfl; exact hxj hadj
      have hjx : j ≠ x := by rintro rfl; exact hxi hadj.symm
      refine ⟨_, Or.inl ⟨i, j, ⟨hadj, ?_, ?_⟩, rfl⟩, ?_⟩
      · simp [hix, hxi]
      · simp [hjx, hxj]
      · rw [L i j _ hadj.ne]
        constructor
        · simpa [Finsupp.single_apply, Ne.symm hix] using hi
        · simpa [Finsupp.single_apply, Ne.symm hjx] using hj
    · rintro ⟨s, (⟨i, j, ⟨hadj, -, -⟩, rfl⟩ | ⟨y, hy, rfl⟩), hs⟩
      · exact ⟨_, ⟨i, j, ⟨hadj, trivial, trivial⟩, rfl⟩, hs.trans (by simp)⟩
      · refine ⟨_, ⟨x, y, ⟨hy, trivial, trivial⟩, rfl⟩, ?_⟩
        rw [add_comm]
        have hs' : Finsupp.single y 1 ≤ m := hs
        exact add_le_add hs' le_rfl
  constructor
  · intro h m hm
    exact (key m).1 (h _ (by simpa using hm))
  · intro h m' hm'
    simp only [Finset.mem_map, addRightEmbedding_apply] at hm'
    obtain ⟨m, hm, rfl⟩ := hm'
    exact (key m).2 (h m hm)
