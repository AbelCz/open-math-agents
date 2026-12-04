import OMAStatements.S_mo_412187
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_412187

universe v u

theorem OMA.aux : ∀ (C : Type u) [Category.{v} C] [HasPullbacks C] [HasPushouts C] (A B Z : C),
    (∀ (f : A ⟶ Z) (g : B ⟶ Z),
      let S := (inward f).comp (outward g)
      ∃ e : S.apex ≅ pullback f g,
        e.hom ≫ pullback.fst f g = S.l ∧ e.hom ≫ pullback.snd f g = S.r) ∧
    (∀ (f : Z ⟶ A) (g : Z ⟶ B),
      let S := (inward f.op).comp (outward g.op)
      ∃ e : pushout f g ≅ unop S.apex,
        pushout.inl f g ≫ e.hom = S.l.unop ∧ pushout.inr f g ≫ e.hom = S.r.unop) := by
  intro C _ _ _ A B Z
  constructor
  · intro f g
    refine ⟨Iso.refl (pullback f g), ?_, ?_⟩
    · change 𝟙 _ ≫ pullback.fst f g = pullback.fst f g ≫ 𝟙 A
      simp
    · change 𝟙 _ ≫ pullback.snd f g = pullback.snd f g ≫ 𝟙 B
      simp
  · intro f g
    refine ⟨pushoutIsoUnopPullback f g, ?_, ?_⟩
    · change _ = (pullback.fst f.op g.op ≫ 𝟙 _).unop
      rw [Category.comp_id]
      exact pushoutIsoUnopPullback_inl_hom f g
    · change _ = (pullback.snd f.op g.op ≫ 𝟙 _).unop
      rw [Category.comp_id]
      exact pushoutIsoUnopPullback_inr_hom f g

theorem OMA.solution : type_of% @OMA.S_mo_412187.main := by
  intro C _ _ _ A B Z
  exact OMA.aux C A B Z
