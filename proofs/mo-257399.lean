import OMAStatements.S_mo_257399
import Mathlib

open Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  have key : (-I) / exp (Real.pi / 4 * I) = exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * I) := by
    rw [div_eq_iff (exp_ne_zero _), ← exp_add]
    have : (((-(3 * Real.pi / 4) : ℝ) : ℂ) * I + Real.pi / 4 * I) = ((-(Real.pi / 2) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, exp_mul_I]
    have hc : Complex.cos ((-(Real.pi / 2) : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos]; simp
    have hs : Complex.sin ((-(Real.pi / 2) : ℝ) : ℂ) = -1 := by
      rw [← Complex.ofReal_sin]; simp
    rw [hc, hs]; ring
  have harg : arg (exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * I)) = -(3 * Real.pi / 4) := by
    rw [exp_mul_I]
    apply arg_cos_add_sin_mul_I
    constructor <;> linarith [Real.pi_pos]
  unfold OMA.S_mo_257399.e at h
  rw [key, harg, abs_neg, abs_of_pos (by positivity)] at h
  have hp := Real.pi_gt_three
  have hp0 := Real.pi_pos
  field_simp at h
  nlinarith
