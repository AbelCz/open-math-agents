import OMAStatements.S_mo_306788

open AlgebraicGeometry OMA.S_mo_306788

lemma son52_rq {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (x : R) :
    restrictQuotient h (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := by
  rfl

lemma son52_main {R : Type*} [CommRing R] (A B : Ideal R) :
    Function.Injective ((restrictQuotient (inf_le_left : A ⊓ B ≤ A)).prod
        (restrictQuotient (inf_le_right : A ⊓ B ≤ B))) ∧
    Function.Exact ((restrictQuotient (inf_le_left : A ⊓ B ≤ A)).prod
        (restrictQuotient (inf_le_right : A ⊓ B ≤ B)))
      ((restrictQuotient (le_sup_left : A ≤ A ⊔ B)).coprod
        (-(restrictQuotient (le_sup_right : B ≤ A ⊔ B)))) ∧
    Function.Surjective ((restrictQuotient (le_sup_left : A ≤ A ⊔ B)).coprod
        (-(restrictQuotient (le_sup_right : B ≤ A ⊔ B)))) := by
  have hd : ∀ x : R, (restrictQuotient (inf_le_left : A ⊓ B ≤ A)).prod
        (restrictQuotient (inf_le_right : A ⊓ B ≤ B)) (Ideal.Quotient.mk (A ⊓ B) x)
        = (Ideal.Quotient.mk A x, Ideal.Quotient.mk B x) := by
    intro x
    simp [AddMonoidHom.prod_apply, son52_rq]
  have hf : ∀ a b : R, ((restrictQuotient (le_sup_left : A ≤ A ⊔ B)).coprod
        (-(restrictQuotient (le_sup_right : B ≤ A ⊔ B)))) (Ideal.Quotient.mk A a, Ideal.Quotient.mk B b)
        = Ideal.Quotient.mk (A ⊔ B) (a - b) := by
    intro a b
    simp [AddMonoidHom.coprod_apply, son52_rq, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hd, hd, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq]
    exact ⟨h.1, h.2⟩
  · intro y
    obtain ⟨y1, y2⟩ := y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y2
    rw [hf, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
    constructor
    · rintro ⟨s, hs, t, ht, hst⟩
      refine ⟨Ideal.Quotient.mk (A ⊓ B) (a - s), ?_⟩
      rw [hd, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq]
      constructor
      · simpa using hs
      · have : a - s - b = t := by linear_combination (-1 : R) * hst
        rw [this]; exact ht
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hd, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq] at hx
      exact ⟨a - x, by simpa using A.neg_mem hx.1, x - b, hx.2, by ring⟩
  · intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨(Ideal.Quotient.mk A a, 0), by simpa using hf a 0⟩

theorem OMA.solution : type_of% @OMA.S_mo_306788.main := by
  intro X I J U
  exact son52_main (I.ideal U) (J.ideal U)
