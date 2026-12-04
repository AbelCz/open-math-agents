import OMAStatements.S_arxiv_2410_18776

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L hKc hLc hK hL y hy z hz
  have h1 : OMA.S_arxiv_2410_18776.radial (K ×ˢ L) (y, z) =
      OMA.S_arxiv_2410_18776.radial K y ×ˢ OMA.S_arxiv_2410_18776.radial L z := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨y1, z1⟩, ⟨hy1, hz1⟩, r, hr, hv⟩
      have ha : a = r • (y1 - y) := congrArg Prod.fst hv
      have hb : b = r • (z1 - z) := congrArg Prod.snd hv
      exact ⟨⟨y1, hy1, r, hr, ha⟩, ⟨z1, hz1, r, hr, hb⟩⟩
    · rintro ⟨⟨y1, hy1, r1, hr1, ha⟩, ⟨z1, hz1, r2, hr2, hb⟩⟩
      have ha' : a = r1 • (y1 - y) := ha
      have hb' : b = r2 • (z1 - z) := hb
      by_cases h0 : max r1 r2 = 0
      · have e1 : r1 = 0 := le_antisymm (h0 ▸ le_max_left r1 r2) hr1
        have e2 : r2 = 0 := le_antisymm (h0 ▸ le_max_right r1 r2) hr2
        refine ⟨(y, z), ⟨hy, hz⟩, 0, le_rfl, ?_⟩
        rw [ha', hb', e1, e2]
        simp
      · have hr : 0 < max r1 r2 := lt_of_le_of_ne (le_max_of_le_left hr1) (Ne.symm h0)
        refine ⟨(y + (r1 / max r1 r2) • (y1 - y), z + (r2 / max r1 r2) • (z1 - z)), ⟨?_, ?_⟩,
          max r1 r2, hr.le, ?_⟩
        · exact hK.add_smul_sub_mem hy hy1
            ⟨div_nonneg hr1 hr.le, (div_le_one hr).mpr (le_max_left _ _)⟩
        · exact hL.add_smul_sub_mem hz hz1
            ⟨div_nonneg hr2 hr.le, (div_le_one hr).mpr (le_max_right _ _)⟩
        · rw [ha', hb']
          refine Prod.ext ?_ ?_ <;>
            simp [add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hr.ne']
  refine ⟨h1, by rw [h1, closure_prod_eq], fun μ => ?_⟩
  constructor
  · intro h
    constructor
    · intro y1 hy1
      have h2 := h (y1, z) ⟨hy1, hz⟩
      simpa using h2
    · intro z1 hz1
      have h2 := h (y, z1) ⟨hy, hz1⟩
      simpa using h2
  · rintro ⟨ha, hb⟩ ⟨y1, z1⟩ ⟨hy1, hz1⟩
    have e : ((y1, z1) - (y, z) : Y × Z) = ContinuousLinearMap.inl ℝ Y Z (y1 - y) +
        ContinuousLinearMap.inr ℝ Y Z (z1 - z) := by simp
    show μ ((y1, z1) - (y, z)) ≤ 0
    rw [e, map_add]
    have h3 : μ (ContinuousLinearMap.inl ℝ Y Z (y1 - y)) ≤ 0 := ha y1 hy1
    have h4 : μ (ContinuousLinearMap.inr ℝ Y Z (z1 - z)) ≤ 0 := hb z1 hz1
    linarith
