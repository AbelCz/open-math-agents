import OMAStatements.S_mo_39939
import Mathlib

open AlgebraicGeometry CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_39939.main := by
  intro X _ I U res
  have hres : ∀ f : Γ(X, ⊤), X.basicOpen (res.hom f) = U ⊓ X.basicOpen f :=
    fun f => Scheme.basicOpen_res _ _ _
  have hle : ∀ f ∈ I, X.basicOpen f ≤ U := fun f hf =>
    le_iSup (fun g : I => X.basicOpen (g : Γ(X, ⊤))) ⟨f, hf⟩
  have hmap : Ideal.map res.hom I = Ideal.span (res.hom '' (I : Set Γ(X, ⊤))) := rfl
  constructor
  · intro hU
    rw [hmap, ← hU.iSup_basicOpen_eq_self_iff]
    apply le_antisymm
    · exact iSup_le fun g => Scheme.basicOpen_le _ _
    · show (⨆ f : I, X.basicOpen (f : Γ(X, ⊤))) ≤ _
      refine iSup_le fun f => ?_
      have h1 : X.basicOpen (f : Γ(X, ⊤)) = X.basicOpen (res.hom f) := by
        rw [hres]; exact (inf_eq_right.mpr (hle f f.2)).symm
      rw [h1]
      exact le_iSup (fun g : (res.hom '' (I : Set Γ(X, ⊤))) => X.basicOpen (g : Γ(X, U)))
        ⟨res.hom f, f, f.2, rfl⟩
  · intro h
    apply isAffineOpen_of_isAffineOpen_basicOpen U (res.hom '' (I : Set Γ(X, ⊤)))
      (by rw [← hmap]; exact h)
    rintro _ ⟨f, hf, rfl⟩
    rw [hres, inf_eq_right.mpr (hle f hf)]
    exact (isAffineOpen_top X).basicOpen f
