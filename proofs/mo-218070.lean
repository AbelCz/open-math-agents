import OMAStatements.S_mo_218070

theorem OMA.solution : type_of% @OMA.S_mo_218070.main := by
  intro s k m ell hl hls p hdist hblocks hint
  classical
  constructor
  · have hinj : Function.Injective p := by
      intro i j h
      by_contra hne
      exact hdist i j hne (by rw [h])
    have := Fintype.card_le_of_injective p hinj
    simpa [Fintype.card_fun] using this
  · let fib : Fin m → Fin k → Finset (Fin (s * k)) := fun i a => Finset.univ.filter fun x => p i x = a
    let T : Fin m → Finset (Finset (Fin (s * k))) := fun i =>
      Finset.univ.biUnion (fun a => (fib i a).powersetCard (ell + 1))
    have hTcard : ∀ i, (T i).card = k * s.choose (ell + 1) := by
      intro i
      rw [Finset.card_biUnion]
      · simp [fib, hblocks]
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro S hSa hSb
        rw [Finset.mem_powersetCard] at hSa hSb
        have hne : S.Nonempty := by
          rw [← Finset.card_pos]; omega
        obtain ⟨x, hx⟩ := hne
        have h1 := (Finset.mem_filter.mp (hSa.1 hx)).2
        have h2 := (Finset.mem_filter.mp (hSb.1 hx)).2
        exact hab (h1.symm.trans h2)
    have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ j ∈ (Finset.univ : Finset (Fin m)),
        i ≠ j → Disjoint (T i) (T j) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro S hSi hSj
      obtain ⟨a, _, hSa⟩ := Finset.mem_biUnion.mp hSi
      obtain ⟨b, _, hSb⟩ := Finset.mem_biUnion.mp hSj
      rw [Finset.mem_powersetCard] at hSa hSb
      have hsub : S ⊆ Finset.univ.filter fun x => p i x = a ∧ p j x = b := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Finset.mem_filter.mp (hSa.1 hx)).2, (Finset.mem_filter.mp (hSb.1 hx)).2⟩
      have := Finset.card_le_card hsub
      have := hint i j hij a b
      omega
    have hsubset : Finset.univ.biUnion T ⊆ Finset.powersetCard (ell + 1) (Finset.univ : Finset (Fin (s * k))) := by
      intro S hS
      obtain ⟨i, _, hSi⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨a, _, hSa⟩ := Finset.mem_biUnion.mp hSi
      rw [Finset.mem_powersetCard] at hSa ⊢
      exact ⟨Finset.subset_univ _, hSa.2⟩
    have h1 := Finset.card_le_card hsubset
    rw [Finset.card_biUnion hdisj, Finset.card_powersetCard] at h1
    simp only [hTcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.card_univ] at h1
    simpa [Fintype.card_fin, mul_assoc] using h1
