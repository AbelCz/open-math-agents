import OMAStatements.S_arxiv_2607_28614

-- Problem: Tampered Memory Elephant Random Walk on One-Dimensional Integer Lattice
-- Upstream: formal-conjectures statements/arxiv-2607.28614.lean:0 (declaration OMA.S_arxiv_2607_28614.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2607_28614 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp hl ht hs x
  obtain ⟨hp0, hp1⟩ := hp
  have hts : 0 < t + s := by linarith
  have hD : 0 < t + s - (2 * p - 1) * t := by nlinarith
  have key0 : (driftMatrix p t s).mulVec x 0 + driftOffset l t s 0 =
      ((2 * p - 1) * t / (t + s) - 1) * x 0 + (2 * l - 1) * t * s / (t + s) := by
    simp [driftMatrix, driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key1 : (driftMatrix p t s).mulVec x 1 + driftOffset l t s 1 =
      (2 * p - 1) * s / (t + s) * x 0 - x 1 + (2 * l - 1) * s ^ 2 / (t + s) := by
    simp [driftMatrix, driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  constructor
  · intro h
    have e0 : ((2 * p - 1) * t / (t + s) - 1) * x 0 + (2 * l - 1) * t * s / (t + s) = 0 := by
      rw [← key0]; exact congrFun h 0
    have e1 : (2 * p - 1) * s / (t + s) * x 0 - x 1 + (2 * l - 1) * s ^ 2 / (t + s) = 0 := by
      rw [← key1]; exact congrFun h 1
    have x0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD.ne']
      field_simp at e0
      linear_combination -e0
    have x1 : x 1 = (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t) := by
      have e2 : x 1 = (2 * p - 1) * s / (t + s) * x 0 + (2 * l - 1) * s ^ 2 / (t + s) := by
        linarith
      rw [e2, x0]
      field_simp
      ring
    ext i
    fin_cases i
    · simpa using x0
    · simpa using x1
  · intro h
    have x0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by rw [h]; simp
    have x1 : x 1 = (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t) := by rw [h]; simp
    ext i
    fin_cases i
    · show (driftMatrix p t s).mulVec x 0 + driftOffset l t s 0 = 0
      rw [key0, x0]
      field_simp
      ring
    · show (driftMatrix p t s).mulVec x 1 + driftOffset l t s 1 = 0
      rw [key1, x0, x1]
      field_simp
      ring
