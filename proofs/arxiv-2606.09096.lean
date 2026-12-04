import OMAStatements.S_arxiv_2606_09096
import Mathlib

open OMA.S_arxiv_2606_09096 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main := by
  intro a n z ha
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  set w : ℂ := z + (Real.pi : ℂ) * n / a with hw
  have hint : ∀ x : ℝ, intervalMode a n x * Complex.exp (Complex.I * z * x) =
      Complex.exp (Complex.I * w * x) := by
    intro x
    unfold intervalMode
    rw [← Complex.exp_add]
    congr 1
    rw [hw]; ring
  simp only [hint]
  split_ifs with h
  · rw [h]
    simp
    ring
  · have hc : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero h
    rw [integral_exp_mul_complex hc]
    have e1 : (a : ℂ) * z + n * (Real.pi : ℂ) = w * a := by
      rw [hw]; field_simp
    rw [e1, Complex.sin]
    rw [div_eq_div_iff hc h]
    have e2 : Complex.I * w * ((-a : ℝ) : ℂ) = -(w * a) * Complex.I := by push_cast; ring
    have e3 : Complex.I * w * (a : ℂ) = (w * a) * Complex.I := by ring
    rw [e2, e3]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(Complex.exp (-(w * a) * Complex.I) - Complex.exp (w * a * Complex.I)) * w) * hI
