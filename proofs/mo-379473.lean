import OMAStatements.S_mo_379473
import Mathlib

open CategoryTheory OMA.S_mo_379473

theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  refine ⟨?_, ?_⟩
  · intro C _ x y f
    refine ⟨⟨⟨x, Iso.refl x, f⟩, by ext; simp⟩, ?_⟩
    intro p q
    constructor
    · intro h
      refine ⟨p.left ≪≫ q.left.symm, ⟨?_, ?_⟩, ?_⟩
      · ext; simp
      · ext
        have := congrArg Iso.hom h
        simp only [Iso.trans_hom, Iso.symm_hom] at this ⊢
        rw [Category.assoc, ← this]
        simp
      · rintro a ⟨ha1, ha2⟩
        ext
        have := congrArg Iso.hom ha1
        simp only [Iso.trans_hom] at this
        simp only [Iso.trans_hom, Iso.symm_hom]
        exact (Iso.eq_comp_inv q.left).mpr this
    · rintro ⟨a, ⟨ha1, ha2⟩, _⟩
      rw [← ha1, ← ha2]
      ext
      simp
  · intro C D _ _ F x y p
    simp [restrictFiber]
