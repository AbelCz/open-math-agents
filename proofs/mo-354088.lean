import OMAStatements.S_mo_354088

open OMA.S_mo_354088 NumberField

section
variable {R : Type} [CommRing R] {M Q : Type} [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]

noncomputable def fibEquiv (N : Submodule R M) :
    {f : {f : M →ₗ[R] Q // Function.Surjective f} // f.1.ker = N} ≃ ((M ⧸ N) ≃ₗ[R] Q) where
  toFun f := (Submodule.quotEquivOfEq N f.1.1.ker f.2.symm).trans (f.1.1.quotKerEquivOfSurjective f.1.2)
  invFun φ := ⟨⟨φ.toLinearMap ∘ₗ N.mkQ, φ.surjective.comp (Submodule.mkQ_surjective N)⟩, by
    simp [LinearMap.ker_comp]⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    simp
  right_inv φ := by
    apply LinearEquiv.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H x => simp

end

noncomputable def autEquiv {R : Type} [CommRing R] {A Q : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup Q] [Module R Q] (ψ : A ≃ₗ[R] Q) : (A ≃ₗ[R] Q) ≃ (Q ≃ₗ[R] Q) where
  toFun φ := ψ.symm.trans φ
  invFun σ := ψ.trans σ
  left_inv φ := by ext x; simp
  right_inv σ := by ext x; simp

lemma card_main {R : Type} [CommRing R] (d : ℕ) (Q : Type) [AddCommGroup Q] [Module R Q] :
    Cardinal.mk {N : Submodule R (Fin d → R) // Nonempty (((Fin d → R) ⧸ N) ≃ₗ[R] Q)} *
      Cardinal.mk (Q ≃ₗ[R] Q) =
    Cardinal.mk {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤} := by
  classical
  let T := {f : (Fin d → R) →ₗ[R] Q // Function.Surjective f}
  let S := {N : Submodule R (Fin d → R) // Nonempty (((Fin d → R) ⧸ N) ≃ₗ[R] Q)}
  let F : T → S := fun f => ⟨f.1.ker, ⟨f.1.quotKerEquivOfSurjective f.2⟩⟩
  have hT : Cardinal.mk T = Cardinal.mk S * Cardinal.mk (Q ≃ₗ[R] Q) := by
    rw [← Cardinal.mk_congr (Equiv.sigmaFiberEquiv F)]
    rw [Cardinal.mk_sigma]
    have : ∀ N : S, Cardinal.mk {f : T // F f = N} = Cardinal.mk (Q ≃ₗ[R] Q) := by
      intro N
      obtain ⟨ψ⟩ := N.2
      apply Cardinal.mk_congr
      refine (Equiv.subtypeEquivRight (fun f => ?_)).trans ((fibEquiv N.1).trans (autEquiv ψ))
      exact Subtype.ext_iff
    simp only [this]
    exact Cardinal.sum_const' _ _
  have hV : T ≃ {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤} := by
    let b := Pi.basisFun R (Fin d)
    refine
      { toFun := fun f => ⟨fun i => f.1 (b i), ?_⟩
        invFun := fun v => ⟨b.constr R v.1, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · have hf : f.1 = b.constr R (fun i => f.1 (b i)) := b.ext (fun i => by simp)
      have h1 := LinearMap.range_eq_top.mpr f.2
      rw [hf, b.constr_range R] at h1
      exact h1
    · have h1 : LinearMap.range (b.constr R v.1) = ⊤ := by
        rw [b.constr_range R]; exact v.2
      exact LinearMap.range_eq_top.mp h1
    · intro f
      apply Subtype.ext
      exact (b.ext (fun i => by simp)).symm
    · intro v
      apply Subtype.ext
      funext i
      simp
  rw [← hT]
  exact (Cardinal.mk_congr hV)

theorem OMA.solution : type_of% @OMA.S_mo_354088.main := by
  intro K _ _ d I _ R Q
  exact card_main d Q
