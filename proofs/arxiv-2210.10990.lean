import OMAStatements.S_arxiv_2210_10990

open scoped Matrix.Norms.Frobenius NNReal

namespace Fab4AQ
open OMA.S_arxiv_2210_10990

theorem op_le {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin A w‖ ≤ ‖A‖ * ‖w‖ := by
  have h1 := Matrix.frobenius_norm_mul A (Matrix.replicateCol Unit (WithLp.ofLp w))
  rw [← Matrix.replicateCol_mulVec, Matrix.frobenius_norm_replicateCol,
    Matrix.frobenius_norm_replicateCol] at h1
  exact h1

theorem fderiv_le {m : ℕ} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ‖jacobian f y - jacobian f x‖ := by
  have hA : Matrix.toEuclideanLin (jacobian f y - jacobian f x) =
      (fderiv ℝ f y - fderiv ℝ f x).toLinearMap := by
    unfold jacobian
    rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro w
  have e : (fderiv ℝ f y - fderiv ℝ f x) w =
      Matrix.toEuclideanLin (jacobian f y - jacobian f x) w := by
    rw [hA]; rfl
  rw [e]
  exact op_le _ w

end Fab4AQ

open Fab4AQ OMA.S_arxiv_2210_10990 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990.main := by
  intro m f v C hv hfv hdiff hL x hx
  have hconv : Convex ℝ (convexHull ℝ (Set.range v)) := convex_convexHull ℝ _
  have hbdd : Bornology.IsBounded (convexHull ℝ (Set.range v)) :=
    ((Set.finite_range v).isCompact_convexHull ℝ).isBounded
  have hD0 : 0 ≤ Metric.diam (convexHull ℝ (Set.range v)) := Metric.diam_nonneg
  have hbound : ∀ y ∈ convexHull ℝ (Set.range v),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C * Metric.diam (convexHull ℝ (Set.range v)) := by
    intro y hy
    have h1 := fderiv_le f x y
    have h2 := hL.dist_le_mul y hy x hx
    rw [dist_eq_norm] at h2
    have h3 := Metric.dist_le_diam_of_mem hbdd hy hx
    have hC : (0 : ℝ) ≤ C := C.coe_nonneg
    calc ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ‖jacobian f y - jacobian f x‖ := h1
      _ ≤ C * dist y x := h2
      _ ≤ C * Metric.diam (convexHull ℝ (Set.range v)) := mul_le_mul_of_nonneg_left h3 hC
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hzK : ∀ i, z i ∈ convexHull ℝ (Set.range v) := fun i => subset_convexHull ℝ _ (hz i)
  have hp : ∑ i, w i • f (z i) ∈ (affineSpan ℝ (Set.range (f ∘ v)) : Set _) := by
    apply convexHull_subset_affineSpan
    refine mem_convexHull_of_exists_fintype w (fun i => f (z i)) hw0 hw1 ?_ rfl
    intro i
    obtain ⟨j, hj⟩ := hz i
    exact ⟨j, by simp [hj]⟩
  refine le_trans (Metric.infDist_le_dist_of_mem hp) ?_
  rw [dist_eq_norm]
  have hφ : ∑ i, w i • (fderiv ℝ f x) (z i - x) = 0 := by
    have : ∑ i, w i • (fderiv ℝ f x) (z i - x) = (fderiv ℝ f x) (∑ i, w i • (z i - x)) := by
      simp only [map_sum, map_smul]
    rw [this]
    have h0 : ∑ i, w i • (z i - x) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hsum, sub_self]
    rw [h0, map_zero]
  have hid : f x - ∑ i, w i • f (z i) =
      -∑ i, w i • (f (z i) - f x - (fderiv ℝ f x) (z i - x)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hφ, ← Finset.sum_smul, hw1, one_smul, sub_zero]
    abel
  rw [hid, norm_neg]
  have hR : ∀ i, ‖w i • (f (z i) - f x - (fderiv ℝ f x) (z i - x))‖ ≤
      w i * (C * Metric.diam (convexHull ℝ (Set.range v)) ^ 2) := by
    intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i)]
    apply mul_le_mul_of_nonneg_left _ (hw0 i)
    have h1 := hconv.norm_image_sub_le_of_norm_fderiv_le' hdiff hbound hx (hzK i)
    have h3 : ‖z i - x‖ ≤ Metric.diam (convexHull ℝ (Set.range v)) := by
      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hbdd (hzK i) hx
    have hC : (0 : ℝ) ≤ C := C.coe_nonneg
    calc _ ≤ C * Metric.diam (convexHull ℝ (Set.range v)) * ‖z i - x‖ := h1
      _ ≤ C * Metric.diam (convexHull ℝ (Set.range v)) * Metric.diam (convexHull ℝ (Set.range v)) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hC hD0)
      _ = C * Metric.diam (convexHull ℝ (Set.range v)) ^ 2 := by ring
  calc ‖∑ i, w i • (f (z i) - f x - (fderiv ℝ f x) (z i - x))‖
      ≤ ∑ i, ‖w i • (f (z i) - f x - (fderiv ℝ f x) (z i - x))‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i * (C * Metric.diam (convexHull ℝ (Set.range v)) ^ 2) :=
        Finset.sum_le_sum (fun i _ => hR i)
    _ = C * Metric.diam (convexHull ℝ (Set.range v)) ^ 2 := by
        rw [← Finset.sum_mul, hw1, one_mul]
