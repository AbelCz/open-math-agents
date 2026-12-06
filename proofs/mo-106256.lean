import OMAStatements.S_mo_106256
import Mathlib

open OMA.S_mo_106256 in
theorem OMA.solution : type_of% @OMA.S_mo_106256.main := by
  have hdet : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (N : Set (Matrix (Fin 2) (Fin 2) ℂ)),
      N = OMA.S_mo_106256.orbit M → ∀ P ∈ N, P.det = M.det := by
    intro M N hN P hP
    subst hN
    obtain ⟨g, rfl⟩ := hP
    have h1 : ((g : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := g.2
    have h2 : (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 :=
      (g⁻¹).2
    rw [Matrix.det_mul, Matrix.det_mul, h1, h2]; ring
  constructor
  · intro hcl
    have hsub : closure (OMA.S_mo_106256.orbit !![0, 0; 1, 0]) ⊆ {M | M.det = 0} := by
      refine closure_minimal ?_ (isClosed_eq (continuous_id.matrix_det) continuous_const)
      intro P hP
      have := hdet _ _ rfl P hP
      simpa [Matrix.det_fin_two] using this
    have hmem : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ closure (OMA.S_mo_106256.orbit !![0, 0; 1, 0]) := by
      rw [hcl]; simp [OMA.S_mo_106256.sl2]
    have := hsub hmem
    simp [Matrix.det_fin_two] at this
  · intro h
    have hmem : (2 : ℂ) • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ OMA.S_mo_106256.orbit !![1, 0; 0, -1] := by
      rw [h]; exact ⟨2, rfl⟩
    have := hdet _ _ rfl _ hmem
    simp [Matrix.det_fin_two] at this
    norm_num at this
