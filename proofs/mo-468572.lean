import OMAStatements.S_mo_468572
import Mathlib

open WeakDual

theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  refine ⟨fun x z => ?_, fun I => ?_⟩
  · rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨CharacterSpace.equivAlgHom f, hf⟩
    · rintro ⟨φ, hφ⟩
      exact ⟨CharacterSpace.equivAlgHom.symm φ, by simpa using hφ⟩
  · have key : ∀ (φ ψ : A →ₐ[ℂ] ℂ), (∀ a, φ a = 0 ↔ ψ a = 0) → φ = ψ := by
      intro φ ψ h
      apply AlgHom.ext
      intro a
      have h1 : φ (a - algebraMap ℂ A (φ a)) = 0 := by simp
      have h2 := (h _).mp h1
      simp at h2
      exact (sub_eq_zero.mp h2).symm
    have hne : ∀ f : characterSpace ℂ A, RingHom.ker f ≠ ⊤ := by
      intro f h
      have : (1 : A) ∈ RingHom.ker f := by rw [h]; trivial
      rw [RingHom.mem_ker] at this
      have h1 : f 1 = 1 := map_one f
      rw [h1] at this
      exact one_ne_zero this
    constructor
    · intro hI
      have hI' : RingHom.ker I.toCharacterSpace = I :=
        (hI.eq_of_le (hne _) (fun a ha => by
          rw [RingHom.mem_ker]; exact I.toCharacterSpace_apply_eq_zero_of_mem ha)).symm
      refine ⟨I.toCharacterSpace, hI', ?_⟩
      · intro ψ hψ
        have hψ' : RingHom.ker ψ = RingHom.ker I.toCharacterSpace := hψ.trans hI'.symm
        have := key (CharacterSpace.equivAlgHom ψ) (CharacterSpace.equivAlgHom I.toCharacterSpace)
          (fun a => by
            have := SetLike.ext_iff.mp hψ' a
            simpa [RingHom.mem_ker] using this)
        exact CharacterSpace.equivAlgHom.injective this
    · rintro ⟨φ, hφ, -⟩
      rw [← hφ]
      exact RingHom.ker_isMaximal_of_surjective φ
        (fun c => ⟨algebraMap ℂ A c, (CharacterSpace.equivAlgHom φ).commutes c⟩)
