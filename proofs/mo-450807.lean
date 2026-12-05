import OMAStatements.S_mo_450807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by
  constructor
  · intro f hf x
    have hq : ∀ q : ℚ, f (q : ℝ) = q * f 1 := by
      intro q
      have := f.map_smul q (1 : ℝ)
      simp only [Rat.smul_def, mul_one] at this
      rw [this]
    have h0 : 0 ≤ f 1 := by
      have := hf (zero_le_one : (0 : ℝ) ≤ 1)
      simpa using this
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x < x + ε / (f 1 + 1) by
        have : 0 < ε / (f 1 + 1) := by positivity
        linarith)
      calc f x ≤ f r := hf hr1.le
        _ = r * f 1 := hq r
        _ ≤ (x + ε / (f 1 + 1)) * f 1 := mul_le_mul_of_nonneg_right hr2.le h0
        _ = x * f 1 + ε * (f 1 / (f 1 + 1)) := by ring
        _ ≤ x * f 1 + ε := by
          have : f 1 / (f 1 + 1) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          nlinarith
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x - ε / (f 1 + 1) < x by
        have : 0 < ε / (f 1 + 1) := by positivity
        linarith)
      have h1 : f r ≤ f x := hf hr2.le
      have h2 : (x - ε / (f 1 + 1)) * f 1 ≤ r * f 1 := mul_le_mul_of_nonneg_right hr1.le h0
      have h3 : ε * (f 1 / (f 1 + 1)) ≤ ε := by
        have : f 1 / (f 1 + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        nlinarith
      have h4 : (x - ε / (f 1 + 1)) * f 1 = x * f 1 - ε * (f 1 / (f 1 + 1)) := by ring
      rw [hq r] at h1
      linarith
  · have hn : (Real.sqrt 2) ∉ Submodule.span ℚ ({1} : Set ℝ) := by
      intro h
      rw [Submodule.mem_span_singleton] at h
      obtain ⟨q, hq⟩ := h
      exact irrational_sqrt_two ⟨q, by simpa using hq⟩
    obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let ψ : ℝ →ₗ[ℚ] ℝ := (Algebra.linearMap ℚ ℝ).comp φ
    refine ⟨LinearMap.id, LinearMap.id + ψ, fun q => ?_, ?_⟩
    · have : φ (q : ℝ) = 0 := by
        have hmem : (q : ℝ) ∈ Submodule.span ℚ ({1} : Set ℝ) :=
          Submodule.mem_span_singleton.2 ⟨q, by simp⟩
        have := Submodule.mem_map_of_mem (f := φ) hmem
        rw [hφ'] at this
        simpa using this
      simp [ψ, this]
    · intro h
      apply hφ
      have : ψ (Real.sqrt 2) = 0 := by
        have := h
        simp at this
        exact this
      simpa [ψ] using this
