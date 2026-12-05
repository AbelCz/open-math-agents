import OMAStatements.S_mo_262877
import Mathlib

open OMA.S_mo_262877 in
theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hKstar 𝒜 h𝒜 ε T hT
  have hKsmul : ∀ (c : ℂ) (x : R), x ∈ K → c • x ∈ K := fun c x hx => by
    rw [Algebra.smul_def]; exact K.mul_mem_left _ _ hx
  set D : R := T - star T with hDdef
  have hD : ∀ a ∈ 𝒜, D * a ∈ K := fun a ha => (hT a ha).2.2
  have hD' : ∀ a ∈ 𝒜, a * D ∈ K := by
    intro a ha
    have h1 := hKstar _ (hD (star a) (h𝒜 a ha))
    have h2 : star (D * star a) = -(a * D) := by
      simp [hDdef, star_mul, mul_sub]
    rw [h2] at h1
    simpa using K.neg_mem h1
  set S : R := (1 / 2 : ℂ) • (T + star T) with hS
  have hSD : S = T - (1 / 2 : ℂ) • D := by
    rw [hS, hDdef]; module
  have hSstar : star S = S := by
    rw [hS]; simp [star_smul, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hT a ha
    refine ⟨?_, ?_, ?_⟩
    · have : S * a - ε a • (a * S) = (T * a - ε a • (a * T)) - (1 / 2 : ℂ) • (D * a)
          + ((ε a) / 2) • (a * D) := by
        rw [hSD]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
        module
      rw [this]
      exact K.add_mem (K.sub_mem h1 (hKsmul _ _ (hD a ha))) (hKsmul _ _ (hD' a ha))
    · have hTa : D * (T * a) ∈ K := by
        have : T * a = (T * a - ε a • (a * T)) + ε a • (a * T) := by abel
        rw [this, mul_add, mul_smul_comm, ← mul_assoc]
        exact K.add_mem (K.mul_mem_left _ _ h1) (hKsmul _ _ (K.mul_mem_right _ _ (hD a ha)))
      have : (S * S - 1) * a = (T * T - 1) * a - (1 / 2 : ℂ) • (T * (D * a))
          - (1 / 2 : ℂ) • (D * (T * a)) + (1 / 4 : ℂ) • (D * (D * a)) := by
        rw [hSD]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
        module
      rw [this]
      exact K.add_mem (K.sub_mem (K.sub_mem h2 (hKsmul _ _ (K.mul_mem_left _ _ (hD a ha))))
        (hKsmul _ _ hTa)) (hKsmul _ _ (K.mul_mem_left _ _ h3))
    · rw [hSstar, sub_self, zero_mul]; exact K.zero_mem
  · intro a ha
    have : (T - S) * a = (1 / 2 : ℂ) • (D * a) := by
      rw [hSD]; simp only [sub_mul, smul_mul_assoc]; module
    rw [this]; exact hKsmul _ _ (hD a ha)
  · intro γ hγ1 hγ2 hγ3
    have h1 : γ * star T * γ = -star T := by
      have := congrArg star hγ3
      simpa [star_mul, hγ2, mul_assoc] using this
    have : γ * S * γ = (1 / 2 : ℂ) • (γ * T * γ) + (1 / 2 : ℂ) • (γ * star T * γ) := by
      rw [hS]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
    rw [this, hγ3, h1, hS]
    module
