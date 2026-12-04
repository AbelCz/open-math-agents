import OMAStatements.S_mo_243301
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  refine ⟨by simp, ?_, ?_⟩
  · intro t
    have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * lambda * (s : ℂ)) (Complex.I * lambda * 1) t :=
      h1.const_mul _
    have h3 := (h2.cexp).mul_const u₀
    exact h3.congr_deriv (by ring)
  · intro t
    have e : Complex.I * lambda * (t : ℂ) = ((lambda * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul]
