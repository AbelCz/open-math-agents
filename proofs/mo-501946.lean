import OMAStatements.S_mo_501946
import Mathlib

open MeasureTheory OMA.S_mo_501946

lemma cont_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (g : C(X, ℝ)) : Integrable g μ :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

noncomputable def lamM {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (v : C(X, ℝ)) : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, v x * f x ∂μ
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add]
    exact integral_add (cont_integrable μ (v * f)) (cont_integrable μ (v * g))
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1; ext x; ring

noncomputable def kW {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (W : Submodule ℝ C(X, ℝ)) {m : ℕ}
    (u v : Fin m → C(X, ℝ)) (hu : ∀ i, u i ∈ W) : W →ₗ[ℝ] W :=
  LinearMap.codRestrict W
    (∑ i, ((lamM μ (v i)) ∘ₗ W.subtype).smulRight (u i))
    (fun w => by
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hu i)))

lemma kernelDet_eq {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (W : Submodule ℝ C(X, ℝ))
    [FiniteDimensional ℝ W] {m : ℕ} (u v : Fin m → C(X, ℝ)) (hu : ∀ i, u i ∈ W) :
    kernelDet μ u v = LinearMap.det (1 + kW μ W u v hu) := by
  let b := Module.finBasis ℝ W
  let A : Matrix (Fin (Module.finrank ℝ W)) (Fin m) ℝ := fun k j => b.repr ⟨u j, hu j⟩ k
  let B : Matrix (Fin m) (Fin (Module.finrank ℝ W)) ℝ := fun i k => lamM μ (v i) (b k : C(X, ℝ))
  have hBA : B * A = Matrix.of fun i j => ∫ x, v i x * u j x ∂μ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    have h1 : (u j : C(X, ℝ)) = ∑ k, b.repr ⟨u j, hu j⟩ k • (b k : C(X, ℝ)) := by
      have := congrArg Subtype.val (b.sum_repr ⟨u j, hu j⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    have h2 : lamM μ (v i) (u j) = ∑ k, lamM μ (v i) (b k : C(X, ℝ)) * b.repr ⟨u j, hu j⟩ k := by
      conv_lhs => rw [h1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    exact h2.symm
  have hK : LinearMap.toMatrix b b (kW μ W u v hu) = A * B := by
    ext l k
    have hkW : kW μ W u v hu (b k) =
        ∑ i, lamM μ (v i) (b k : C(X, ℝ)) • (⟨u i, hu i⟩ : W) := by
      apply Subtype.ext
      simp [kW, Submodule.coe_sum]
    rw [LinearMap.toMatrix_apply, hkW, Matrix.mul_apply]
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, A, B]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_one, hK, Matrix.det_one_add_mul_comm,
    hBA]
  rfl

lemma rep_eq {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {m : ℕ} (u v : Fin m → C(X, ℝ))
    (w : C(X, ℝ)) (y : X) :
    ∑ i, (∫ x, v i x * w x ∂μ) * u i y = ∫ x, (∑ i, u i y * v i x) * w x ∂μ := by
  calc ∑ i, (∫ x, v i x * w x ∂μ) * u i y = ∑ i, ∫ x, u i y * (v i x * w x) ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, mul_comm]
    _ = ∫ x, ∑ i, u i y * (v i x * w x) ∂μ := by
        rw [integral_finset_sum]
        intro i _
        exact (cont_integrable μ (v i * w)).const_mul _
    _ = ∫ x, (∑ i, u i y * v i x) * w x ∂μ := by
        congr 1; ext x
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem OMA.solution : type_of% @OMA.S_mo_501946.main := by
  intro X _ _ _ _ μ _ m n u v u' v' h
  let W : Submodule ℝ C(X, ℝ) := Submodule.span ℝ (Set.range u ∪ Set.range u')
  haveI : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range u).union (Set.finite_range u'))
  have hu : ∀ i, u i ∈ W := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hu' : ∀ i, u' i ∈ W := fun i => Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  rw [kernelDet_eq μ W u v hu, kernelDet_eq μ W u' v' hu']
  have : kW μ W u v hu = kW μ W u' v' hu' := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    simp only [kW, LinearMap.codRestrict_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, Submodule.subtype_apply]
    ext y
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have e1 := rep_eq μ u v (w : C(X, ℝ)) y
    have e2 := rep_eq μ u' v' (w : C(X, ℝ)) y
    simp only [lamM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [e1, e2]
    congr 1; ext x
    rw [h x y]
  rw [this]
