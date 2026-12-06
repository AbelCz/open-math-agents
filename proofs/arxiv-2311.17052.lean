import OMAStatements.S_arxiv_2311_17052

-- Problem: A large-scale particle system with independent jumps and distributed synchronization
-- Upstream: formal-conjectures statements/arxiv-2311.17052.lean:0 (declaration OMA.S_arxiv_2311_17052.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hlam
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ lam = s ^ 2 :=
    ⟨Real.sqrt lam, Real.sqrt_pos.2 hlam, (Real.sq_sqrt hlam.le).symm⟩
  have hsq : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs.le
  simp only [hsq]
  have hL : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, OMA.S_arxiv_2311_17052.L (-ζ) = 1 / (1 - ζ) := by
    intro ζ hζ
    have h1 : ζ - 1 < 0 := by linarith [hζ.2]
    unfold OMA.S_arxiv_2311_17052.L
    have : ∀ x : ℝ, Real.exp (- -ζ * x) * Real.exp (-x) = Real.exp ((ζ - 1) * x) := by
      intro x
      rw [← Real.exp_add]; congr 1; ring
    simp only [this]
    rw [integral_exp_mul_Ioi h1]
    simp
    have : (1 - ζ) ≠ 0 := by linarith [hζ.2]
    have : (ζ - 1) ≠ 0 := by linarith [hζ.2]
    field_simp
    ring
  have hv : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
      OMA.S_arxiv_2311_17052.v (s ^ 2) ζ = s ^ 2 / (1 - ζ) + 1 / ζ := by
    intro ζ hζ
    unfold OMA.S_arxiv_2311_17052.v
    rw [hL ζ hζ]
    have h1 : (1 - ζ) ≠ 0 := by linarith [hζ.2]
    have h2 : ζ ≠ 0 := hζ.1.ne'
    field_simp
    ring
  have hid : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
      OMA.S_arxiv_2311_17052.v (s ^ 2) ζ - (1 + s) ^ 2 = ((1 + s) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) := by
    intro ζ hζ
    rw [hv ζ hζ]
    have h1 : (1 - ζ) ≠ 0 := by linarith [hζ.2]
    have h2 : ζ ≠ 0 := hζ.1.ne'
    field_simp
    ring
  have hs1 : (0 : ℝ) < 1 + s := by linarith
  have hmem0 : 1 / (1 + s) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hs1]; linarith
  have hval0 : OMA.S_arxiv_2311_17052.v (s ^ 2) (1 / (1 + s)) = (1 + s) ^ 2 := by
    have := hid _ hmem0
    have e : (1 + s) * (1 / (1 + s)) - 1 = 0 := by field_simp; ring
    rw [e, zero_pow two_ne_zero, zero_div] at this
    linarith
  have hanti : ∀ ζ1 ζ2 : ℝ, 0 < ζ1 → ζ1 < ζ2 → ζ2 ≤ 1 / (1 + s) →
      OMA.S_arxiv_2311_17052.v (s ^ 2) ζ2 < OMA.S_arxiv_2311_17052.v (s ^ 2) ζ1 := by
    intro ζ1 ζ2 h1 h12 h2
    have hlt : 1 / (1 + s) < 1 := hmem0.2
    have hm1 : ζ1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1, by linarith⟩
    have hm2 : ζ2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [hv ζ1 hm1, hv ζ2 hm2]
    have hz2 : (1 + s) * ζ2 ≤ 1 := by
      have := (le_div_iff₀ hs1).1 (by linarith : ζ2 ≤ 1 / (1 + s))
      linarith
    have a1 : s * ζ1 < 1 - ζ1 := by nlinarith
    have a2 : s * ζ2 ≤ 1 - ζ2 := by nlinarith
    have hkey : s ^ 2 * ζ1 * ζ2 < (1 - ζ1) * (1 - ζ2) := by
      have := mul_lt_mul a1 a2 (mul_pos hs (by linarith)) (by linarith)
      nlinarith
    have e1 : (1 - ζ1) ≠ 0 := by linarith [hm1.2]
    have e2 : (1 - ζ2) ≠ 0 := by linarith [hm2.2]
    have e3 : ζ1 ≠ 0 := h1.ne'
    have e4 : ζ2 ≠ 0 := (by linarith : 0 < ζ2).ne'
    rw [← sub_pos]
    have : s ^ 2 / (1 - ζ1) + 1 / ζ1 - (s ^ 2 / (1 - ζ2) + 1 / ζ2) =
        (ζ2 - ζ1) * ((1 - ζ1) * (1 - ζ2) - s ^ 2 * ζ1 * ζ2) /
          (ζ1 * ζ2 * ((1 - ζ1) * (1 - ζ2))) := by
      field_simp
      ring
    rw [this]
    apply div_pos (mul_pos (by linarith) (by linarith))
    have p1 : 0 < 1 - ζ1 := by linarith [hm1.2]
    have p2 : 0 < 1 - ζ2 := by linarith [hm2.2]
    have p3 : 0 < ζ2 := by linarith
    positivity
  have hinj : ∀ ζ1 ζ2 : ℝ, 0 < ζ1 → ζ1 ≤ 1 / (1 + s) → 0 < ζ2 → ζ2 ≤ 1 / (1 + s) →
      OMA.S_arxiv_2311_17052.v (s ^ 2) ζ1 = OMA.S_arxiv_2311_17052.v (s ^ 2) ζ2 → ζ1 = ζ2 := by
    intro ζ1 ζ2 h1 h1' h2 h2' h
    rcases lt_trichotomy ζ1 ζ2 with hl | he | hg
    · have := hanti ζ1 ζ2 h1 hl h2'; linarith
    · exact he
    · have := hanti ζ2 ζ1 h2 hg h1'; linarith
  refine ⟨hv, ⟨⟨1 / (1 + s), hmem0, hval0⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    have := hid ζ hζ
    have h3 : 0 ≤ ((1 + s) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) := by
      apply div_nonneg (sq_nonneg _)
      exact (mul_pos hζ.1 (by linarith [hζ.2])).le
    linarith
  · intro ζ hζ
    constructor
    · intro h
      have h0 := hid ζ hζ
      rw [h, sub_self] at h0
      have hne : ζ * (1 - ζ) ≠ 0 := (mul_pos hζ.1 (by linarith [hζ.2])).ne'
      have := (div_eq_zero_iff.1 h0.symm).resolve_right hne
      have h4 : (1 + s) * ζ - 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 this
      rw [eq_div_iff hs1.ne']
      linarith
    · intro h; rw [h]; exact hval0
  · intro w hw
    have hwpos : 0 < w := by nlinarith
    set B : ℝ := 1 + w - s ^ 2 with hBdef
    have hB : 0 < B := by rw [hBdef]; nlinarith
    have hD : 0 ≤ B ^ 2 - 4 * w := by
      have : B ^ 2 - 4 * w = (w - (1 + s) ^ 2) * (w - (1 - s) ^ 2) := by rw [hBdef]; ring
      rw [this]
      exact mul_nonneg (by linarith) (by nlinarith)
    set r : ℝ := Real.sqrt (B ^ 2 - 4 * w) with hrdef
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = B ^ 2 - 4 * w := Real.sq_sqrt hD
    have hrB : r < B := by
      rw [hrdef, Real.sqrt_lt' hB]
      nlinarith
    have hzeta : OMA.S_arxiv_2311_17052.zetaInv (s ^ 2) w = (B - r) / (2 * w) := rfl
    rw [hzeta]
    have hpos : 0 < (B - r) / (2 * w) := div_pos (by linarith) (by linarith)
    have hle : (B - r) / (2 * w) ≤ 1 / (1 + s) := by
      rw [div_le_div_iff₀ (by linarith) hs1]
      by_contra hcon
      push Not at hcon
      have hx : r * (1 + s) < B * (1 + s) - 2 * w := by linarith
      have hnn : 0 ≤ r * (1 + s) := by positivity
      have hsq2 := mul_self_lt_mul_self hnn hx
      have : w ≥ (1 + s) ^ 2 := hw
      nlinarith [mul_pos hs hwpos]
    have hmem : (B - r) / (2 * w) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpos, lt_of_le_of_lt hle hmem0.2⟩
    have hf : w * ((B - r) / (2 * w)) ^ 2 - B * ((B - r) / (2 * w)) + 1 = 0 := by
      field_simp
      nlinarith [hr2]
    have hval : OMA.S_arxiv_2311_17052.v (s ^ 2) ((B - r) / (2 * w)) = w := by
      rw [hv _ hmem]
      have h1 : (1 - (B - r) / (2 * w)) ≠ 0 := by linarith [hmem.2]
      have h2 : (B - r) / (2 * w) ≠ 0 := hpos.ne'
      rw [div_add_div _ _ h1 h2, div_eq_iff (mul_ne_zero h1 h2)]
      rw [hBdef] at hf
      linear_combination hf
    refine ⟨⟨hpos, hle⟩, fun ζ hζ => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact hinj ζ _ hζ.1 hζ.2 hpos hle (h.trans hval.symm)
    · rw [h]; exact hval


