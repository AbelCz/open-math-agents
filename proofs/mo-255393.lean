import OMAStatements.S_mo_255393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have hnorm : ∀ t : ℝ, 0 < t → ‖OMA.S_mo_255393.integrand Y L t‖ = t ^ (-2:ℝ) := by
    intro t ht
    unfold OMA.S_mo_255393.integrand
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_div, norm_one,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, Real.rpow_neg ht.le]
    norm_num
  refine ⟨hnorm, fun hint => ?_⟩
  have h2 : MeasureTheory.IntegrableOn (fun t => ‖OMA.S_mo_255393.integrand Y L t‖) (Set.Ioo (0:ℝ) 1) :=
    MeasureTheory.Integrable.norm hint
  have h3 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2:ℝ)) (Set.Ioo (0:ℝ) 1) := by
    refine h2.congr_fun (fun t ht => hnorm t ht.1) measurableSet_Ioo
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-2:ℝ)) (t := 1) one_pos).1 h3
  norm_num at this
