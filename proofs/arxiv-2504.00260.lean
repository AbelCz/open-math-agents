import OMAStatements.S_arxiv_2504_00260

namespace Fab4P
open OMA.S_arxiv_2504_00260

theorem prec_refl {I J : Type*} (B : (I →₀ ℤ) →+ (J →₀ ℤ)) (x : J →₀ ℤ) : Precedes B x x :=
  ⟨0, fun i => le_refl _, by simp⟩

theorem prec_trans {I J : Type*} (B : (I →₀ ℤ) →+ (J →₀ ℤ)) (x y z : J →₀ ℤ)
    (h1 : Precedes B x y) (h2 : Precedes B y z) : Precedes B x z := by
  obtain ⟨c, hc, e⟩ := h1
  obtain ⟨c', hc', e'⟩ := h2
  refine ⟨c + c', fun i => ?_, ?_⟩
  · have := hc i
    have := hc' i
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  · rw [map_add, ← e, ← e']
    abel

theorem prec_antisymm {I J : Type*} (B : (I →₀ ℤ) →+ (J →₀ ℤ)) (hB : Function.Injective B)
    (x y : J →₀ ℤ) (h1 : Precedes B x y) (h2 : Precedes B y x) : x = y := by
  obtain ⟨c, hc, e⟩ := h1
  obtain ⟨c', hc', e'⟩ := h2
  have h0 : B (c + c') = B 0 := by
    rw [map_add, ← e, ← e', map_zero]
    abel
  have hcc := hB h0
  have hc0 : c = 0 := by
    ext i
    have h := DFunLike.congr_fun hcc i
    have := hc i
    have := hc' i
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h ⊢
    omega
  rw [hc0, map_zero] at e
  exact (sub_eq_zero.mp e).symm

noncomputable def po {I J : Type*} (B : (I →₀ ℤ) →+ (J →₀ ℤ)) (hB : Function.Injective B) :
    PartialOrder (J →₀ ℤ) where
  le := Precedes B
  lt := fun a b => Precedes B a b ∧ ¬ Precedes B b a
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_refl := prec_refl B
  le_trans := prec_trans B
  le_antisymm := prec_antisymm B hB

theorem thm {I : Type*} (A : Monomial I →+ Monomial I) (hA : Function.Injective A)
    (T : Monomial I ≃+ Monomial I) :
    ∃ order : PartialOrder (Monomial I), ∀ x y,
      (@LE.le _ order.toLE x y ↔ Precedes (T.toAddMonoidHom.comp A) x y) ∧
      (Precedes (T.toAddMonoidHom.comp A) x y ↔ Precedes A (T.symm x) (T.symm y)) := by
  refine ⟨po (T.toAddMonoidHom.comp A) (fun a b h => hA (T.injective h)), fun x y => ⟨Iff.rfl, ?_⟩⟩
  constructor
  · rintro ⟨c, hc, e⟩
    refine ⟨c, hc, ?_⟩
    have e' : y - x = T (A c) := e
    rw [← map_sub, e']
    exact T.symm_apply_apply _
  · rintro ⟨c, hc, e⟩
    refine ⟨c, hc, ?_⟩
    show y - x = T (A c)
    rw [← e, map_sub, T.apply_symm_apply, T.apply_symm_apply]

end Fab4P

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d hinj T
  exact Fab4P.thm _ hinj T
