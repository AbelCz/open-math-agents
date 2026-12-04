import OMAStatements.S_arxiv_1803_00416
import Mathlib

namespace OMA.S_arxiv_1803_00416

private lemma gen_comm {V : Type} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    generator G u * generator G v = generator G v * generator G u := by
  have hr : FreeGroup.of u * FreeGroup.of v * (FreeGroup.of v * FreeGroup.of u)⁻¹ ∈
      Subgroup.normalClosure (relations G) :=
    Subgroup.subset_normalClosure ⟨u, v, h, rfl⟩
  have h1 : (QuotientGroup.mk (FreeGroup.of u * FreeGroup.of v *
      (FreeGroup.of v * FreeGroup.of u)⁻¹) : ArtinGroup G) = 1 :=
    (QuotientGroup.eq_one_iff _).2 hr
  have h2 : generator G u * generator G v * (generator G v * generator G u)⁻¹ = 1 := h1
  exact mul_inv_eq_one.mp h2

private lemma lift_rel {V : Type} (G : SimpleGraph V) {K : Type} [Group K] (F : V → K)
    (hF : ∀ u v, G.Adj u v → F u * F v = F v * F u) :
    ∀ r ∈ relations G, FreeGroup.lift F r = 1 := by
  rintro r ⟨u, v, h, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [hF u v h]; simp

end OMA.S_arxiv_1803_00416

open OMA.S_arxiv_1803_00416 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main := by
  classical
  intro V W G H f
  let φ : ArtinGroup G →* ArtinGroup H :=
    PresentedGroup.toGroup (f := fun v => generator H (f v))
      (lift_rel G _ (fun u v h => gen_comm H (f.map_rel_iff.mpr h)))
  let R : W → ArtinGroup G := fun w => if h : ∃ v, f v = w then generator G h.choose else 1
  have hR : ∀ v, R (f v) = generator G v := by
    intro v
    have h : ∃ v', f v' = f v := ⟨v, rfl⟩
    simp only [R, dif_pos h]
    congr 1
    exact f.injective h.choose_spec
  let ρ : ArtinGroup H →* ArtinGroup G :=
    PresentedGroup.toGroup (f := R) (lift_rel H _ (by
      intro a b hab
      by_cases ha : ∃ v, f v = a
      · by_cases hb : ∃ v, f v = b
        · obtain ⟨u, rfl⟩ := ha
          obtain ⟨v, rfl⟩ := hb
          rw [hR, hR]
          exact gen_comm G (f.map_rel_iff.mp hab)
        · simp [R, dif_neg hb]
      · simp [R, dif_neg ha]))
  have hρφ : ∀ a, ρ (φ a) = a := by
    have : ρ.comp φ = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro v
      show ρ (φ (PresentedGroup.of v)) = PresentedGroup.of v
      have e1 : φ (PresentedGroup.of v) = generator H (f v) := PresentedGroup.toGroup.of _
      rw [e1]
      have e2 : ρ (generator H (f v)) = R (f v) := PresentedGroup.toGroup.of _
      rw [e2, hR]; rfl
    intro a
    exact DFunLike.congr_fun this a
  have hinj : Function.Injective φ := Function.LeftInverse.injective hρφ
  refine ⟨⟨⟨fun a => ⟨φ a.val, ?_⟩, ?_⟩, ?_⟩⟩
  · obtain ⟨v, g, hvg⟩ := a.property
    refine ⟨f v, φ g, ?_⟩
    rw [hvg]
    have e1 : φ (generator G v) = generator H (f v) := PresentedGroup.toGroup.of _
    simp only [map_mul, map_inv, e1]
  · intro a b hab
    apply Subtype.ext
    exact hinj (congrArg Subtype.val hab)
  · intro a b
    show (_ ≠ _ ∧ Commute (φ a.val) (φ b.val)) ↔ (a ≠ b ∧ Commute a.val b.val)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 (by rw [h]), ?_⟩
      apply hinj
      simpa [Commute, SemiconjBy] using h2
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 (Subtype.ext (hinj (congrArg Subtype.val h))), ?_⟩
      exact h2.map φ
