import OMAStatements.S_mo_215296

open OMA.S_mo_215296

lemma posdef_aux (s x y : ℝ) (hs : s ^ 2 < 1) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + 2 * s * x * y + y ^ 2 := by
  have e : x ^ 2 + 2 * s * x * y + y ^ 2 = (x + s * y) ^ 2 + (1 - s ^ 2) * y ^ 2 := by ring
  rw [e]
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by tauto
    have : 0 < x ^ 2 := by positivity
    simpa using this
  · have h1 : 0 < y ^ 2 := by positivity
    have h2 : 0 < (1 - s ^ 2) * y ^ 2 := mul_pos (by linarith) h1
    nlinarith [sq_nonneg (x + s * y)]

theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r h0 h1
  have hr : r ^ 2 < 1 := by nlinarith
  refine ⟨fun x y h => posdef_aux r x y hr h, fun x y h => ?_, ?_, ?_⟩
  · have := posdef_aux (-r) x y (by simpa using hr) h
    have e : x ^ 2 - 2 * r * x * y + y ^ 2 = x ^ 2 + 2 * (-r) * x * y + y ^ 2 := by ring
    rw [e]; exact this
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [R] at this
    linarith
  · unfold D
    congr 1
    rw [show (1 : ℝ) + -r = 1 - r by ring, show (1 : ℝ) - -r = 1 + r by ring]
    ring
