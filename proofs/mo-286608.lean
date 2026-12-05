import OMAStatements.S_mo_286608
import Mathlib

open Matrix OMA.S_mo_286608

theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by
  intro n A hA t ht
  have ht' : t ∈ Set.range hA.eigenvalues := by
    rcases ht with h | h
    · exact h.1
    · exact h.1
  obtain ⟨i, hi⟩ := ht'
  constructor
  · intro hflat
    have hev : A *ᵥ (⇑(hA.eigenvectorBasis i) : Fin (n + 1) → ℂ) =
        (t : ℂ) • ⇑(hA.eigenvectorBasis i) := by
      rw [hA.mulVec_eigenvectorBasis i, hi]
      ext j
      simp [Complex.real_smul]
    set u : Fin (n + 1) → ℂ := ⇑(hA.eigenvectorBasis i) with hu
    have hu0 : u ≠ 0 := by
      intro h
      have := hA.eigenvectorBasis.orthonormal.ne_zero i
      apply this
      ext j
      simpa using congrFun h j
    have hf := hflat u hu0 hev
    have hu00 : u 0 ≠ 0 := by
      intro h0
      apply hu0
      ext j
      have := hf j 0
      rw [h0] at this
      simpa using this
    refine ⟨(u 0)⁻¹ • u, ?_, ?_, ?_, ?_⟩
    · rw [mulVec_smul, hev, smul_comm]
    · simp [hu00]
    · intro j
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, hf j 0]
      exact inv_mul_cancel₀ (by simpa using hu00)
    · intro w hw hw0
      by_contra hne
      have hsub : A *ᵥ (w - (u 0)⁻¹ • u) = (t : ℂ) • (w - (u 0)⁻¹ • u) := by
        rw [mulVec_sub, hw, mulVec_smul, hev, smul_sub, smul_comm]
      have hf2 := hflat _ (sub_ne_zero.2 hne) hsub
      have h00 : (w - (u 0)⁻¹ • u) 0 = 0 := by simp [hw0, hu00]
      apply hne
      ext j
      have := hf2 j 0
      rw [h00] at this
      have h1 : (w - (u 0)⁻¹ • u) j = 0 := by simpa using this
      simpa [sub_eq_zero] using h1
  · rintro ⟨v, hv, hv0, hv1, huniq⟩ u hu0 hu
    have hu00 : u 0 ≠ 0 := by
      intro h0
      have : v + u = v := by
        apply huniq
        · rw [mulVec_add, hv, hu, smul_add]
        · simp [hv0, h0]
      apply hu0
      simpa using this
    have : (u 0)⁻¹ • u = v := by
      apply huniq
      · rw [mulVec_smul, hu, smul_comm]
      · simp [hu00]
    have hu' : u = u 0 • v := by
      rw [← this, smul_smul, mul_inv_cancel₀ hu00, one_smul]
    intro i j
    rw [hu']
    simp [norm_mul, hv1]
