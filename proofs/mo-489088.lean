import OMAStatements.S_mo_489088

open scoped ComplexOrder
open CStarModule in
theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q hP hQ D Dadj hadj a ha
  refine ⟨fun x h => ?_, fun L => ?_⟩
  · set z : E := D ⟨a • (x : E), h⟩ - a • D x with hz
    have h0 : ∀ y : Q, inner A z (y : E) = 0 := by
      intro y
      have h1 := hadj ⟨a • (x : E), h⟩ y
      have h2 := hadj x y
      rw [hz, CStarModule.inner_sub_left, h1, CStarModule.inner_op_smul_left, CStarModule.inner_op_smul_left, ← h2]
      simp
    have hcl : IsClosed {y : E | inner A y z = 0} :=
      isClosed_eq ((CStarModule.continuous_inner (A := A) (E := E)).comp
        (continuous_id.prodMk continuous_const)) continuous_const
    have hall : ∀ y : E, inner A y z = 0 := by
      intro y
      have hQ' : Dense (Q : Set E) := hQ
      have : y ∈ closure (Q : Set E) := hQ'.closure_eq ▸ Set.mem_univ y
      have hsub : (Q : Set E) ⊆ {y : E | inner A y z = 0} := by
        intro y' hy'
        have := h0 ⟨y', hy'⟩
        have h3 := congrArg star this
        simpa [CStarModule.star_inner] using h3
      exact (closure_minimal hsub hcl) this
    have : z = 0 := (CStarModule.inner_self (A := A)).1 (hall z)
    exact sub_eq_zero.1 this
  · let f : (P.comap (L a).toLinearMap ⊓ P : Submodule ℂ E) →ₗ[ℂ] E :=
      { toFun := fun x => D ⟨L a x.val, x.property.1⟩ - L a (D ⟨x.val, x.property.2⟩)
        map_add' := by
          intro x y
          have e1 : (⟨L a (x + y).val, (x + y).property.1⟩ : P) =
              ⟨L a x.val, x.property.1⟩ + ⟨L a y.val, y.property.1⟩ :=
            Subtype.ext (by simp)
          have e2 : (⟨(x + y).val, (x + y).property.2⟩ : P) =
              ⟨x.val, x.property.2⟩ + ⟨y.val, y.property.2⟩ := Subtype.ext (by simp)
          rw [e1, e2]; simp only [map_add]; abel
        map_smul' := by
          intro c x
          have e1 : (⟨L a (c • x).val, (c • x).property.1⟩ : P) =
              c • ⟨L a x.val, x.property.1⟩ := Subtype.ext (by simp)
          have e2 : (⟨(c • x).val, (c • x).property.2⟩ : P) =
              c • ⟨x.val, x.property.2⟩ := Subtype.ext (by simp)
          rw [e1, e2]; simp only [map_smul, smul_sub, RingHom.id_apply] }
    exact ⟨f, fun x => rfl, fun C hC => LinearMap.ext fun x => hC x⟩
