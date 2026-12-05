import OMAStatements.S_mo_468368

open Filter Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  rcases subsingleton_or_nontrivial H with hs | hn
  · have : A = 0 := Subsingleton.elim _ _
    subst this
    constructor
    · intro h; simp at h
    · rintro ⟨n, hn, h⟩
      simp [zero_pow hn.ne'] at h
  have hle : spectralRadius ℂ A ≤ ‖A‖₊ := spectrum.spectralRadius_le_nnnorm A
  have hfin : spectralRadius ℂ A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  constructor
  · intro h
    have hlt : spectralRadius ℂ A < (‖A‖₊ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, ENNReal.lt_ofReal_iff_toReal_lt hfin]
      linarith
    have ev := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A).eventually
      (gt_mem_nhds hlt)
    obtain ⟨n, hn2, hn1⟩ := (ev.and (eventually_ge_atTop 1)).exists
    have hn0 : n ≠ 0 := by omega
    have h6 : (‖A ^ n‖₊ : ℝ≥0∞) < (‖A‖₊ : ℝ≥0∞) ^ n := by
      have := ENNReal.pow_lt_pow_left hn0 hn2
      rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel (by exact_mod_cast hn0),
        ENNReal.rpow_one] at this
    refine ⟨n, by omega, ?_⟩
    have h7 : (‖A ^ n‖₊ : NNReal) < ‖A‖₊ ^ n := by exact_mod_cast h6
    exact_mod_cast h7
  · rintro ⟨n, hn, h⟩
    have h1 : spectralRadius ℂ A ^ n ≤ spectralRadius ℂ (A ^ n) :=
      spectrum.spectralRadius_pow_le' A n
    have h2 : spectralRadius ℂ (A ^ n) ≤ ‖A ^ n‖₊ := spectrum.spectralRadius_le_nnnorm _
    have h3 := h1.trans h2
    have h4 : (spectralRadius ℂ A).toReal ^ n ≤ ‖A ^ n‖ := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top h3
      simpa [ENNReal.toReal_pow] using this
    have h5 : (spectralRadius ℂ A).toReal < ‖A‖ :=
      lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (h4.trans_lt h)
    linarith
