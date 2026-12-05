import OMAStatements.S_mo_402483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hx hf hg
  have hne : f x ≠ 0 := hx.ne'
  refine ⟨?_, ?_, ?_⟩
  · exact hf.inv hne
  · have h2 : HasDerivAt (fun t => f t * f t) (g x * f x + f x * g x) x := hf.mul hf
    have h3 := hg.neg.div h2 (mul_ne_zero hne hne)
    have key : (fun t => -(g t) / (f t) ^ 2) = fun t => (-(g t)) / (f t * f t) := by
      funext t; ring
    rw [key]
    refine h3.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    ring
  · have hc : 0 < (f x) ^ 3 := by positivity
    rw [le_div_iff₀ hc]
    constructor <;> intro h <;> linarith
