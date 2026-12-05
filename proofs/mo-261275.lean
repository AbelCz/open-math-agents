import OMAStatements.S_mo_261275
import Mathlib

open Matrix MeasureTheory ProbabilityTheory
noncomputable section
open OMA.S_mo_261275
namespace K
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma key (A : Matrix ι ι ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (toEuclideanCLM (𝕜 := ℝ) A) =
      multivariateGaussian 0 (A * Aᵀ) := by
  have hS : (A * Aᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose A
  haveI : IsGaussian ((stdGaussian (EuclideanSpace ℝ ι)).map (toEuclideanCLM (𝕜 := ℝ) A)) := inferInstance
  apply IsGaussian.ext
  · simp only [id]
    rw [integral_id_multivariateGaussian, ContinuousLinearMap.integral_id_map IsGaussian.integrable_id, integral_id_stdGaussian]
    simp
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      covarianceBilin_multivariateGaussian hS]
    have h : ContinuousLinearMap.adjoint (toEuclideanCLM (𝕜 := ℝ) A) = toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← inner_toEuclideanCLM, map_mul, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left, h]
    rfl
end K

namespace K
variable (n : ℕ)

lemma toEuc_apply (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (y : EuclideanSpace ℝ (Fin (n+1))) (k) :
    (toEuclideanCLM (𝕜 := ℝ) A y) k = (A *ᵥ y.ofLp) k := by
  have := inner_toEuclideanCLM A (EuclideanSpace.single k 1) y
  simpa [EuclideanSpace.inner_single_left] using this

lemma neg_inv (U : Set (EuclideanSpace ℝ (Fin (n+1)))) (hU : MeasurableSet U) :
    stdGaussian (EuclideanSpace ℝ (Fin (n+1))) U =
      stdGaussian (EuclideanSpace ℝ (Fin (n+1))) ((fun y => -y) ⁻¹' U) := by
  have h := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin (n+1))))
  conv_lhs => rw [← h]
  rw [Measure.map_apply (by fun_prop) hU]
  rfl

lemma P_std (U : Set (EuclideanSpace ℝ (Fin (n+1)))) (hU : MeasurableSet U) :
    Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1) {x | WithLp.toLp 2 x ∈ U} =
      stdGaussian (EuclideanSpace ℝ (Fin (n+1))) U := by
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) hU]
  rfl

lemma G_std (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (U : Set (EuclideanSpace ℝ (Fin (n+1))))
    (hU : MeasurableSet U) :
    multivariateGaussian 0 (A * Aᵀ) U =
      stdGaussian (EuclideanSpace ℝ (Fin (n+1))) ((toEuclideanCLM (𝕜 := ℝ) A) ⁻¹' U) := by
  rw [← key, Measure.map_apply (by fun_prop) hU]

lemma bridge_eq (μ σ : ℝ) (x : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    bridge n (fun i => μ + σ * x i) k = (bridgeMatrix n σ *ᵥ x) k := by
  have hcard : (∑ i : Fin (n+1), if i ≤ k then (1 : ℝ) else 0) = (k.val : ℝ) + 1 := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun i : Fin (n+1) => i ≤ k) = Finset.Iic k := by
      ext; simp
    rw [this, Fin.card_Iic]; push_cast; ring
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [bridge, bridgeMatrix, mulVec, dotProduct, mul_comm]
  simp only [mul_add, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.sum_sub_distrib, ite_add_zero,
    mul_ite, mul_zero, mul_one, ite_mul, zero_mul, one_mul]
  have h1 : (∑ x : Fin (n+1), if x ≤ k then μ else 0) = ((k.val : ℝ) + 1) * μ := by
    rw [← hcard, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have h2 : (∑ _x : Fin (n+1), μ) = ((n + 1 : ℕ) : ℝ) * μ := by simp
  have e1 : (∑ x_1 : Fin (n+1), if x_1 ≤ k then σ * x x_1 else 0) =
      ∑ x_1 : Fin (n+1), if x_1 ≤ k then x x_1 * σ else 0 :=
    Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [mul_comm]
  have e2 : (∑ x_1 : Fin (n+1), σ * x x_1) = σ * ∑ x_1, x x_1 := (Finset.mul_sum _ _ _).symm
  have e3 : (∑ x_1 : Fin (n+1), x x_1 * (σ * (((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)))) =
      (∑ x_1, x x_1) * (σ * (((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ))) := (Finset.sum_mul _ _ _).symm
  rw [h1, h2, e1, e2, e3]
  have hc : (((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 :=
    div_mul_cancel₀ _ hn
  linear_combination (-μ) * hc

lemma meas (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (a : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, (toEuclideanCLM (𝕜 := ℝ) A y) k ≤ a} := by
  have : {y : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, (toEuclideanCLM (𝕜 := ℝ) A y) k ≤ a} =
      ⋂ k, {y | (toEuclideanCLM (𝕜 := ℝ) A y) k ≤ a} := by ext; simp
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  exact measurableSet_le (by fun_prop) measurable_const


theorem fin' :
    ∀ (n : ℕ) (μ σ a : ℝ),
      let P := Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)
      let A := bridgeMatrix n σ
      let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n+1))) (A * Aᵀ)
      P {x | ∀ k, bridge n (fun i => μ + σ * x i) k ≤ a} =
        G {z | ∀ k, z k ≤ a} ∧
      P {x | ∀ k, a ≤ bridge n (fun i => μ + σ * x i) k} =
        G {z | ∀ k, z k ≤ -a} := by
  intro n μ σ a P A G
  have m1 := meas n A a
  have m2 := meas n A (-a)
  have hneg : MeasurableSet ((fun y : EuclideanSpace ℝ (Fin (n+1)) => -y) ⁻¹'
      {y : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, (toEuclideanCLM (𝕜 := ℝ) A y) k ≤ -a}) :=
    measurable_neg m2
  constructor
  · have e : {x : Fin (n+1) → ℝ | ∀ k, bridge n (fun i => μ + σ * x i) k ≤ a} =
        {x | WithLp.toLp 2 x ∈ {y : EuclideanSpace ℝ (Fin (n+1)) |
          ∀ k, (toEuclideanCLM (𝕜 := ℝ) A y) k ≤ a}} := by
      ext x; simp [bridge_eq, toEuc_apply, A]
    show P _ = G _
    rw [e, P_std n _ m1]
    have := G_std n A {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, z k ≤ a}
      (by
        have : {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, z k ≤ a} = ⋂ k, {z | z k ≤ a} := by ext; simp
        rw [this]
        exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const)
    exact this.symm ▸ rfl
  · have e : {x : Fin (n+1) → ℝ | ∀ k, a ≤ bridge n (fun i => μ + σ * x i) k} =
        {x | WithLp.toLp 2 x ∈ ((fun y : EuclideanSpace ℝ (Fin (n+1)) => -y) ⁻¹'
          {y : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, (toEuclideanCLM (𝕜 := ℝ) A y) k ≤ -a})} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, bridge_eq, map_neg, toEuc_apply, A]
      constructor <;> intro h k <;> have := h k <;> simp [Matrix.mulVec_neg] at this ⊢ <;> linarith
    show P _ = G _
    rw [e, P_std n _ hneg, ← neg_inv n _ m2]
    have := G_std n A {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, z k ≤ -a}
      (by
        have : {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, z k ≤ -a} = ⋂ k, {z | z k ≤ -a} := by ext; simp
        rw [this]
        exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const)
    exact this.symm ▸ rfl

end K
end

theorem OMA.solution : type_of% @OMA.S_mo_261275.main := K.fin'
