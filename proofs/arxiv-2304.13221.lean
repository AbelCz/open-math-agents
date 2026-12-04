import OMAStatements.S_arxiv_2304_13221

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main := by
  intro E _ _ M _ hC hcont K hK δ _
  obtain ⟨C, hC⟩ := hC
  have hjoint : ContinuousOn (fun p : ℝ × E => M p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set E)) := by
    rw [Metric.continuousOn_iff]
    rintro ⟨t, u⟩ ⟨ht, _⟩ ε hε
    obtain ⟨d1, hd1, h1⟩ := (Metric.continuousOn_iff.mp (hcont u)) t ht (ε / 2) (by positivity)
    have hC1 : 0 < |C| + 1 := by positivity
    refine ⟨min d1 (ε / (2 * (|C| + 1))), lt_min hd1 (by positivity), ?_⟩
    rintro ⟨s, v⟩ ⟨hs, _⟩ hd
    rw [Prod.dist_eq, max_lt_iff] at hd
    obtain ⟨hds, hdv⟩ := hd
    simp only at hds hdv hs ht ⊢
    have h2 := h1 s hs (lt_of_lt_of_le hds (min_le_left _ _))
    have h3 : dist v u < ε / (2 * (|C| + 1)) := lt_of_lt_of_le hdv (min_le_right _ _)
    rw [dist_eq_norm] at h2 h3 ⊢
    have e : M s v - M t u = M s (v - u) + (M s u - M t u) := by
      rw [map_sub]; abel
    have h4 : ‖M s (v - u)‖ ≤ (|C| + 1) * ‖v - u‖ := by
      refine ((M s).le_opNorm (v - u)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      linarith [hC s hs, le_abs_self C]
    have h5 : (|C| + 1) * ‖v - u‖ < ε / 2 := by
      have := mul_lt_mul_of_pos_left h3 hC1
      have e2 : (|C| + 1) * (ε / (2 * (|C| + 1))) = ε / 2 := by field_simp
      linarith
    rw [e]
    have := norm_add_le (M s (v - u)) (M s u - M t u)
    linarith
  have hset : (⋃ t ∈ Icc 0 δ, M t '' K) = (fun p : ℝ × E => M p.1 p.2) '' (Icc 0 δ ×ˢ K) := by
    ext x
    simp only [mem_iUnion, mem_image, exists_prop, Prod.exists, mem_prod]
    constructor
    · rintro ⟨t, ht, u, hu, rfl⟩
      exact ⟨t, u, ⟨ht, hu⟩, rfl⟩
    · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩
      exact ⟨t, ht, u, hu, rfl⟩
  rw [hset]
  apply (isCompact_Icc.prod hK).image_of_continuousOn
  apply hjoint.mono
  rintro ⟨t, u⟩ ⟨ht, _⟩
  exact ⟨ht.1, mem_univ _⟩
