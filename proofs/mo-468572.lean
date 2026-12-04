import OMAStatements.S_mo_468572

open WeakDual

theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  have hker : ∀ φ ψ : characterSpace ℂ A, RingHom.ker φ = RingHom.ker ψ → φ = ψ := by
    intro φ ψ h
    ext a
    have h1 : a - algebraMap ℂ A (φ a) ∈ RingHom.ker φ := by
      simp [RingHom.mem_ker, AlgHomClass.commutes]
    rw [h] at h1
    simp [RingHom.mem_ker, AlgHomClass.commutes] at h1
    exact (sub_eq_zero.mp h1).symm
  have hmax : ∀ φ : characterSpace ℂ A, (RingHom.ker φ).IsMaximal := by
    intro φ
    refine RingHom.ker_isMaximal_of_surjective (φ : A →+* ℂ) ?_
    intro z
    exact ⟨algebraMap ℂ A z, by simp [AlgHomClass.commutes]⟩
  refine ⟨?_, ?_⟩
  · intro x z
    constructor
    · intro hz
      obtain ⟨f, hf⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
      exact ⟨CharacterSpace.toAlgHom f, hf⟩
    · rintro ⟨φ, rfl⟩
      exact AlgHom.apply_mem_spectrum φ x
  · intro I
    constructor
    · intro hI
      refine ⟨Ideal.toCharacterSpace I, ?_, ?_⟩
      · have hle : I ≤ RingHom.ker (Ideal.toCharacterSpace I) := fun a ha =>
          Ideal.toCharacterSpace_apply_eq_zero_of_mem I ha
        exact (hI.eq_of_le (hmax _).ne_top hle).symm
      · intro ψ hψ
        apply hker
        rw [hψ]
        have hle : I ≤ RingHom.ker (Ideal.toCharacterSpace I) := fun a ha =>
          Ideal.toCharacterSpace_apply_eq_zero_of_mem I ha
        exact (hI.eq_of_le (hmax _).ne_top hle)
    · rintro ⟨φ, rfl, -⟩
      exact hmax φ
