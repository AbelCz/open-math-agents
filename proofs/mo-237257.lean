import OMAStatements.S_mo_237257

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_237257.main := by
  intro Ω _ μ n X c v hL hI hv
  have h1 : variance (∑ i, X i) μ = ∑ i, variance (X i) μ :=
    IndepFun.variance_sum (s := Finset.univ) (fun i _ => hL i)
      (fun i _ j _ hij => hI i j hij)
  have h2 : (fun ω => c * ∑ i, X i ω) = fun ω => c * (∑ i, X i) ω := by
    funext ω; simp [Finset.sum_apply]
  rw [h2, variance_const_mul, h1]
  simp [hv]
  ring
