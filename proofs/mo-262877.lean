import OMAStatements.S_mo_262877

open OMA.S_mo_262877

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hKs A hAs ε T hT
  have hsm : ∀ (c : ℂ), ∀ x ∈ K, c • x ∈ K := by
    intro c x hx
    rw [Algebra.smul_def]
    exact K.mul_mem_left _ _ hx
  have hDa : ∀ a ∈ A, (T - star T) * a ∈ K := fun a ha => (hT a ha).2.2
  have hDa' : ∀ a ∈ A, a * (T - star T) ∈ K := by
    intro a ha
    have h := hKs _ (hDa (star a) (hAs a ha))
    have : star ((T - star T) * star a) = - (a * (T - star T)) := by
      simp [star_mul, star_sub, mul_sub]
    rw [this] at h
    simpa using K.neg_mem h
  have e0 : ∀ a ∈ A, (T - star T) * (T * a) ∈ K := by
    intro a ha
    obtain ⟨h1, -, -⟩ := hT a ha
    have : T * a = (T * a - ε a • (a * T)) + ε a • (a * T) := by abel
    rw [this, mul_add]
    refine K.add_mem (K.mul_mem_left _ _ h1) ?_
    rw [mul_smul_comm]
    refine hsm _ _ ?_
    rw [← mul_assoc]
    exact K.mul_mem_right _ _ (hDa a ha)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hT a ha
    have hS : star ((1 / 2 : ℂ) • (T + star T)) = (1 / 2 : ℂ) • (T + star T) := by
      simp [star_smul, add_comm]
    refine ⟨?_, ?_, ?_⟩
    · have : (1 / 2 : ℂ) • (T + star T) * a - ε a • (a * ((1 / 2 : ℂ) • (T + star T))) =
          (T * a - ε a • (a * T)) + (-(1/2 : ℂ)) • ((T - star T) * a)
            + (ε a / 2) • (a * (T - star T)) := by
        simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
          smul_smul]
        module
      rw [this]
      exact K.add_mem (K.add_mem h1 (hsm _ _ (hDa a ha))) (hsm _ _ (hDa' a ha))
    · have : ((1 / 2 : ℂ) • (T + star T) * ((1 / 2 : ℂ) • (T + star T)) - 1) * a =
          (1/4 : ℂ) • (4 • ((T * T - 1) * a) - 2 • (T * ((T - star T) * a))
            - 2 • ((T - star T) * ((T * a - ε a • (a * T))))
            - (2 * ε a) • (((T - star T) * a) * T) + (T - star T) * ((T - star T) * a)) := by
        simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
          smul_smul, mul_assoc]
        module
      rw [this]
      refine hsm _ _ (K.add_mem (K.sub_mem (K.sub_mem (K.sub_mem ?_ ?_) ?_) ?_) ?_)
      · have : (4 : ℕ) • ((T * T - 1) * a) = ((4:ℕ):ℂ) • ((T * T - 1) * a) := (Nat.cast_smul_eq_nsmul ℂ _ _).symm
        rw [this]; exact hsm _ _ h2
      · have : (2 : ℕ) • (T * ((T - star T) * a)) = ((2:ℕ):ℂ) • (T * ((T - star T) * a)) := (Nat.cast_smul_eq_nsmul ℂ _ _).symm
        rw [this]; exact hsm _ _ (K.mul_mem_left _ _ (hDa a ha))
      · have : (2 : ℕ) • ((T - star T) * (T * a - ε a • (a * T))) = ((2:ℕ):ℂ) • ((T - star T) * (T * a - ε a • (a * T))) := (Nat.cast_smul_eq_nsmul ℂ _ _).symm
        rw [this]; exact hsm _ _ (K.mul_mem_left _ _ h1)
      · exact hsm _ _ (K.mul_mem_right _ _ (hDa a ha))
      · exact K.mul_mem_left _ _ (hDa a ha)
    · rw [hS]; simp [sub_self]
  · intro a ha
    have : (T - (1 / 2 : ℂ) • (T + star T)) * a = (1/2 : ℂ) • ((T - star T) * a) := by
      simp only [smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub]
      module
    rw [this]; exact hsm _ _ (hDa a ha)
  · intro γ _ hs hγ
    have : star (γ * T * γ) = γ * star T * γ := by simp [star_mul, hs, mul_assoc]
    have h2 : γ * star T * γ = - star T := by
      rw [← this, hγ]; simp
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    simp only [smul_add]
    rw [hγ, h2]; simp; abel
