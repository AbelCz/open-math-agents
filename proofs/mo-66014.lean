import OMAStatements.S_mo_66014
import Mathlib

open OMA.S_mo_66014

lemma son18_l1 (d : ℕ) (x : Space d) : ∑ i, |x i| ≤ Real.sqrt d * ‖x‖ := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ => (1 : ℝ)) (fun i => |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at h1
  have h2 : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [← h2] at h1
  have h3 : (∑ i, |x i|) ^ 2 ≤ (Real.sqrt d * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact h1
  exact le_of_sq_le_sq h3 (by positivity) |> fun h => h

theorem OMA.solution : type_of% @OMA.S_mo_66014.main := by
  intro d ε T f hε hT hT1 hf S
  set b := coordinateBasis d with hb
  set est := interpolate (fun i => f (b i)) with hest
  have hS : S = (1 / 2 : ℝ) • (est + est.adjoint) := rfl
  refine ⟨?_, ?_⟩
  · rw [hS]
    simp [map_add, map_smulₛₗ, ContinuousLinearMap.adjoint_adjoint, add_comm]
  · have hbn : ∀ i, ‖b i‖ = 1 := by
      intro i
      simp [hb, coordinateBasis]
    have hE : ‖est - T‖ ≤ Real.sqrt d * ε := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
      have e1 : (est - T) x = ∑ i, (b.equivFun x i) • (f (b i) - T (b i)) := by
        have h1 : est x = ∑ i, (b.equivFun x i) • f (b i) := by
          simp only [hest, interpolate]
          exact b.constr_apply_fintype ℝ (fun i => f (b i)) x
        have h2 : T x = ∑ i, (b.equivFun x i) • T (b i) := by
          calc T x = T (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun x]
            _ = ∑ i, b.equivFun x i • T (b i) := by rw [map_sum]; simp only [map_smul]
        rw [ContinuousLinearMap.sub_apply, h1, h2, ← Finset.sum_sub_distrib]
        simp [smul_sub]
      have hcoord : ∀ i, b.equivFun x i = x i := by
        intro i; simp [hb, coordinateBasis]
      rw [e1]
      calc ‖∑ i, (b.equivFun x i) • (f (b i) - T (b i))‖
          ≤ ∑ i, ‖(b.equivFun x i) • (f (b i) - T (b i))‖ := norm_sum_le _ _
        _ ≤ ∑ i, |x i| * ε := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_smul, hcoord, Real.norm_eq_abs]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have := hf (b i)
            rw [norm_sub_rev, hbn, mul_one] at this
            exact this
        _ = (∑ i, |x i|) * ε := by rw [Finset.sum_mul]
        _ ≤ (Real.sqrt d * ‖x‖) * ε := mul_le_mul_of_nonneg_right (son18_l1 d x) hε
        _ = Real.sqrt d * ε * ‖x‖ := by ring
    have hST : S - T = (1 / 2 : ℝ) • ((est - T) + (est - T).adjoint) := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [hS, map_sub, hT, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply]
      module
    rw [hST]
    calc ‖(1 / 2 : ℝ) • ((est - T) + (est - T).adjoint)‖
        ≤ (1 / 2 : ℝ) * (‖est - T‖ + ‖(est - T).adjoint‖) := by
          rw [norm_smul]
          simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖est - T‖ := by
          rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]; ring
      _ ≤ _ := hE
