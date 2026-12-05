import OMAStatements.S_mo_247468

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ hμ1
  have e : (1 - μ) / s * s = 1 - μ := by field_simp
  refine ⟨?_, ?_⟩
  · rw [e]
    have : 1 - μ - 1 = -μ := by ring
    rw [this, abs_neg, abs_of_nonneg hμ]
  · intro w hw
    have h1 := (abs_le.mp hw).1
    have h2 : 0 ≤ (1 - μ) / s := div_nonneg (by linarith) hs.le
    rw [abs_of_nonneg h2, div_le_iff₀ hs]
    have h3 : w * s ≤ |w| * s := mul_le_mul_of_nonneg_right (le_abs_self w) hs.le
    linarith
