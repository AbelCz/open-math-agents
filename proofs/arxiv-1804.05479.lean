import OMAStatements.S_arxiv_1804_05479

-- Problem: When is it best to follow the leader?
-- Upstream: formal-conjectures statements/arxiv-1804.05479.lean:0 (declaration OMA.S_arxiv_1804_05479.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_1804_05479 in
lemma OMA.ratio_neg (rho u v : ℝ) (hrho : rho ≠ 0) (huv : v < u) :
    exitRatio (-rho) u v = -1 - exitRatio rho u v := by
  unfold exitRatio
  have hA : 0 < Real.exp (-2 * rho * u) := Real.exp_pos _
  have hB : 0 < Real.exp (-2 * rho * v) := Real.exp_pos _
  have e1 : Real.exp (-2 * -rho * u) = (Real.exp (-2 * rho * u))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have e2 : Real.exp (-2 * -rho * v) = (Real.exp (-2 * rho * v))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [e1, e2]
  have hne : Real.exp (-2 * rho * v) - Real.exp (-2 * rho * u) ≠ 0 := by
    intro h
    have h' : Real.exp (-2 * rho * v) = Real.exp (-2 * rho * u) := by linarith
    have h2 := Real.exp_injective h'
    have h3 : rho * (u - v) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hrho h4
    · linarith
  set A := Real.exp (-2 * rho * u)
  set B := Real.exp (-2 * rho * v)
  have hne3 : A - B ≠ 0 := fun h => hne (by linarith)
  have e3 : A⁻¹ / (B⁻¹ - A⁻¹) = B / (A - B) := by
    have : B⁻¹ - A⁻¹ = (A - B) / (A * B) := by
      field_simp
    rw [this, div_div_eq_mul_div, div_left_inj' hne3]
    field_simp
  rw [e3]
  have e4 : A / (B - A) = -(A / (A - B)) := by
    rw [← neg_sub A B, div_neg]
  rw [e4]
  have e5 : B / (A - B) - A / (A - B) = -1 := by
    rw [← sub_div, ← neg_sub A B, neg_div, div_self hne3]
  linarith

open OMA.S_arxiv_1804_05479 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main := by
  intro x a b drift variance hbx hxa hd hv
  have hrho : drift / variance ≠ 0 := div_ne_zero hd hv.ne'
  have r1 := OMA.ratio_neg (drift / variance) a b hrho (by linarith)
  have r2 := OMA.ratio_neg (drift / variance) x b hrho hbx
  have r3 := OMA.ratio_neg (drift / variance) a x hrho hxa
  have e : -drift / variance = -(drift / variance) := by ring
  unfold upperMean lowerMean
  rw [e, r1, r2, r3]
  constructor
  · field_simp
    ring
  · field_simp
    ring
