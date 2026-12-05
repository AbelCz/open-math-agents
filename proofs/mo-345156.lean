import OMAStatements.S_mo_345156
import Mathlib

open OMA.S_mo_345156

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have h1 : ∀ x y : ℝ, HasDerivAt (fun t => f (t,y)) (4*x*(x^2+y^2)) x := by
    intro x y
    have h := (((hasDerivAt_pow 4 x).add ((hasDerivAt_pow 2 x).const_mul (2*y^2))).add_const (y^4))
    have e : (fun t => f (t,y)) = fun t : ℝ => t^4 + 2*y^2*t^2 + y^4 := by
      funext t; simp only [f]; ring
    rw [e]
    exact h.congr_deriv (by norm_num; ring)
  have h2 : ∀ x y : ℝ, HasDerivAt (fun t => f (x,t)) (4*y*(x^2+y^2)) y := by
    intro x y
    have h := (((hasDerivAt_pow 4 y).add ((hasDerivAt_pow 2 y).const_mul (2*x^2))).add_const (x^4))
    have e : (fun t => f (x,t)) = fun t : ℝ => t^4 + 2*x^2*t^2 + x^4 := by
      funext t; simp only [f]; ring
    rw [e]
    exact h.congr_deriv (by norm_num; ring)
  refine ⟨by unfold f; fun_prop, fun x y => ⟨h1 x y, h2 x y⟩, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨by unfold f; positivity, ?_, ?_, ?_⟩
    · unfold f
      constructor
      · intro h
        have h' : x^2 + y^2 = 0 := by nlinarith [sq_nonneg (x^2+y^2), sq_nonneg x, sq_nonneg y]
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      · rintro ⟨rfl, rfl⟩; norm_num
    · intro h
      unfold f
      have : 0 ≤ x^2 + y^2 := by positivity
      nlinarith
    · intro h
      unfold f
      rw [h]; norm_num
  · intro x y
    constructor
    · rintro ⟨e1, e2⟩
      have : x^2 + y^2 = 0 ∨ (x = 0 ∧ y = 0) := by
        by_cases hs : x^2 + y^2 = 0
        · exact Or.inl hs
        · right
          constructor
          · have := mul_eq_zero.mp (show (4*x) * (x^2+y^2) = 0 by linarith)
            rcases this with h | h
            · linarith
            · exact absurd h hs
          · have := mul_eq_zero.mp (show (4*y) * (x^2+y^2) = 0 by linarith)
            rcases this with h | h
            · linarith
            · exact absurd h hs
      rcases this with h | h
      · constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      · exact h
    · rintro ⟨rfl, rfl⟩; norm_num
  · have : deriv (fun t : ℝ => f (t,0)) = fun x => 4*x*(x^2+0^2) := funext fun x => (h1 x 0).deriv
    rw [this]
    have h : HasDerivAt (fun x : ℝ => 4*x*(x^2+0^2)) 0 0 := by
      have e : (fun x : ℝ => 4*x*(x^2+0^2)) = fun x => 4 * x^3 := by funext x; ring
      rw [e]
      simpa using (hasDerivAt_pow 3 (0:ℝ)).const_mul 4
    exact h.deriv
  · have : deriv (fun t : ℝ => f (0,t)) = fun y => 4*y*(0^2+y^2) := funext fun y => (h2 0 y).deriv
    rw [this]
    have h : HasDerivAt (fun y : ℝ => 4*y*(0^2+y^2)) 0 0 := by
      have e : (fun y : ℝ => 4*y*(0^2+y^2)) = fun y => 4 * y^3 := by funext y; ring
      rw [e]
      simpa using (hasDerivAt_pow 3 (0:ℝ)).const_mul 4
    exact h.deriv
