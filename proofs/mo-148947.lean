import OMAStatements.S_mo_148947

open OMA.S_mo_148947

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m g h x B c hB hc hg hmin
  have key : ∀ w w', c * dist (x w) (x w') ^ 2 ≤ B * |w - w'| := by
    intro w w'
    have h1 := hmin w (x w')
    have h2 := hmin w' (x w)
    rw [dist_comm (x w') (x w)] at h2
    have hgw := abs_le.1 (hg (x w))
    have hgw' := abs_le.1 (hg (x w'))
    have e : (w - w') * (g (x w') - g (x w)) ≤ |w - w'| * (2 * B) := by
      calc (w - w') * (g (x w') - g (x w)) ≤ |(w - w') * (g (x w') - g (x w))| := le_abs_self _
        _ = |w - w'| * |g (x w') - g (x w)| := abs_mul _ _
        _ ≤ |w - w'| * (2 * B) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_le]; constructor <;> linarith
    nlinarith
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨c * ε ^ 2 / (B + 1), by positivity, fun w' hw' => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hd : ε ^ 2 ≤ dist (x w') (x w) ^ 2 := by
    have := dist_nonneg (x := x w') (y := x w)
    nlinarith
  have k := key w' w
  rw [Real.dist_eq] at hw'
  have hB1 : 0 < B + 1 := by linarith
  have h3 : B * |w' - w| ≤ B * (c * ε ^ 2 / (B + 1)) :=
    mul_le_mul_of_nonneg_left hw'.le hB
  have h4 : B * (c * ε ^ 2 / (B + 1)) < c * ε ^ 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hB1]
    have : 0 < c * ε ^ 2 := by positivity
    nlinarith
  nlinarith
