import OMAStatements.S_mo_472679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472679.main := by
  intro G _ _ n ρ H
  constructor
  · intro hinv
    haveI : Module.Free ℤ H := inferInstance
    haveI : Module.Finite ℤ H := inferInstance
    let b := Module.finBasis ℤ H
    let r := Module.finrank ℤ H
    have hr : r ≤ n := by
      have := Submodule.finrank_le H
      simpa using this
    let e : H ≃ₗ[ℤ] (Fin r → ℤ) := b.equivFun
    let A : (Fin r → ℤ) →ₗ[ℤ] (Fin n → ℤ) := H.subtype ∘ₗ (e.symm : (Fin r → ℤ) →ₗ[ℤ] H)
    have hAinj : Function.Injective A := by
      intro x y hxy
      exact e.symm.injective (Subtype.ext hxy)
    refine ⟨r, hr, A, hAinj, ?_, ?_⟩
    · apply le_antisymm
      · rintro _ ⟨y, rfl⟩
        exact (e.symm y).2
      · intro x hx
        exact ⟨e ⟨x, hx⟩, by simp [A]⟩
    · intro g
      let f : H →ₗ[ℤ] H := (ρ g).toLinearMap.restrict (fun x hx => hinv g x hx)
      let B : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
        (e : H →ₗ[ℤ] (Fin r → ℤ)) ∘ₗ f ∘ₗ (e.symm : (Fin r → ℤ) →ₗ[ℤ] H)
      have hBgood : (ρ g).toLinearMap.comp A = A.comp B := by
        ext y
        simp [A, B, f]
      refine ⟨B, hBgood, ?_⟩
      intro B' hB'
      refine LinearMap.ext fun y => hAinj ?_
      have h1 := congrArg (fun L => L y) hB'
      have h2 := congrArg (fun L => L y) hBgood
      exact h1.symm.trans h2
  · rintro ⟨r, hr, A, hAinj, hrange, hB⟩ g x hx
    rw [← hrange] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨B, hB1, _⟩ := hB g
    exact ⟨B y, by simpa using (congrArg (fun L => L y) hB1).symm⟩
