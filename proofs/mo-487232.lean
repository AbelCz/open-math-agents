import OMAStatements.S_mo_487232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  have h : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} =
      (fun x => (x, u x)) '' Set.univ := by
    ext p
    constructor
    · intro hp
      exact ⟨p.1, trivial, Prod.ext rfl hp.symm⟩
    · rintro ⟨x, -, rfl⟩
      rfl
  rw [h]
  exact isPathConnected_univ.image (continuous_id.prodMk hu)
