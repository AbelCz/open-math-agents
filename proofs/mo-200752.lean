import OMAStatements.S_mo_200752

open TensorProduct in
lemma dth_sum {K U : Type} [Field K] [AddCommGroup U] [Module K U] {ι : Type} [Fintype ι]
    (b : Module.Basis ι K U) :
    dualTensorHom K U U (∑ i, b.coord i ⊗ₜ[K] b i) = LinearMap.id := by
  ext m
  simp [map_sum, dualTensorHom_apply]

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  classical
  have inj : Function.Injective (dualTensorHom K U U) :=
    (dualTensorHomEquivOfBasis (N := U) (Module.Basis.ofVectorSpace K U)).injective
  have hcoev : coevaluation K U 1 = ∑ i, b i ⊗ₜ[K] b.coord i := by
    rw [coevaluation_apply_one]
    have h1 := dth_sum (Module.Basis.ofVectorSpace K U)
    have h2 := dth_sum b
    have h3 : (∑ j, (Module.Basis.ofVectorSpace K U).coord j ⊗ₜ[K] (Module.Basis.ofVectorSpace K U) j) =
        ∑ i, b.coord i ⊗ₜ[K] b i := inj (h1.trans h2.symm)
    apply (TensorProduct.comm K U (Module.Dual K U)).injective
    simpa [map_sum] using h3
  have key : ∀ (z : Y ⊗[K] U) (φ : Module.Dual K U),
      (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id (contractRight K U)
        (TensorProduct.assoc K Y U (Module.Dual K U) (z ⊗ₜ[K] φ))) =
      (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id φ z) := by
    intro z φ
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul y u => simp [contractRight_apply]
    | add a c ha hc => simp [TensorProduct.add_tmul, ha, hc]
  rw [hcoev]
  simp only [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simpa using key (f (x ⊗ₜ[K] b i)) (b.coord i)
