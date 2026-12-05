import OMAStatements.S_mo_396623
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t h0 hD hflow hx hint
  have hder : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun s => φ (x s, t - s)) (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => (x s, t - s)) (f (x s) + g (x s), -1) s :=
      (hx s hs).prodMk ((hasDerivAt_id s).const_sub t)
    have h2 := (hD (x s, t - s)).comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    have e : ((f (x s) + g (x s), (-1 : ℝ)) : E × ℝ) =
        (g (x s), 0) + (f (x s), 0) - (0, 1) := by
      ext <;> simp [add_comm]
    rw [e, map_sub, map_add, ← hflow (x s) (t - s)]
    abel
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have e1 : φ (x t, t - t) = x t := by simpa using h0 (x t)
  have e2 : φ (x 0, t - 0) = φ (x 0, t) := by simp
  simp only [e1, e2] at key
  rw [key]
  abel
