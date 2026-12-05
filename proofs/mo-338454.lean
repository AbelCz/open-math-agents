import OMAStatements.S_mo_338454

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by
  intro s hs
  have h1 : (∫ t : ℝ in Ioi 0, Complex.exp ((-s) * t)) = 1 / s := by
    have := integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    rw [this, Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  have h2 : (∫ t : ℝ in Ioi 0, Complex.exp ((-(s+1)) * t)) = 1 / (s+1) := by
    have := integral_exp_mul_complex_Ioi (a := -(s+1)) (by simp; linarith) 0
    have hs0 : s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this; linarith
    rw [this, Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  have i1 := integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
  have i2 := integrableOn_exp_mul_complex_Ioi (a := -(s+1)) (by simp; linarith) 0
  have e : ∀ t : ℝ, Complex.exp (-s * t) * (1 - Complex.exp (-t)) =
      Complex.exp ((-s) * t) - Complex.exp ((-(s+1)) * t) := by
    intro t
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [e]
  rw [integral_sub i1 i2, h1, h2]
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this; linarith
  field_simp
  ring
