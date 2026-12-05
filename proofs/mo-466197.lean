import OMAStatements.S_mo_466197

-- Problem: When does an algebraically independent set "satisfy Noether normalization"?
-- Upstream: formal-conjectures statements/mo-466197.lean:0 (declaration OMA.S_mo_466197.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs f
  letI : Algebra (MvPolynomial (Fin d) k) A := f.toRingHom.toAlgebra
  have hinj : Function.Injective f := ha
  have hst : IsScalarTower k (MvPolynomial (Fin d) k) A := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show algebraMap k A x = f (MvPolynomial.C x)
    simp [f]
  refine ⟨?_, ?_⟩ <;> [skip; skip]
  · intro ⟨_, hfin⟩ x _
    exact Algebra.IsIntegral.isIntegral x
  · intro h
    refine ⟨hinj, ?_⟩
    have hT : Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin k (s : Set A) := by rw [hs]; trivial
      have : Algebra.adjoin k (s : Set A) ≤
          (Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A)).restrictScalars k :=
        Algebra.adjoin_le Algebra.subset_adjoin
      exact this hx
    have hfin : Module.Finite (MvPolynomial (Fin d) k) (Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A)) :=
      Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet h
    rw [hT] at hfin
    exact Module.Finite.equiv (Subalgebra.topEquiv (R := MvPolynomial (Fin d) k) (A := A)).toLinearEquiv
