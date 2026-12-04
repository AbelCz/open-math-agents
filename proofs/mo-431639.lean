import OMAStatements.S_mo_431639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t))
      (a * lam * Real.exp (lam*t) + b * (-lam) * Real.exp (-lam*t)) t := by
    intro t
    have e1 := ((hasDerivAt_id t).const_mul lam).exp.const_mul a
    have e2 := ((hasDerivAt_id t).const_mul (-lam)).exp.const_mul b
    exact (e1.add e2).congr_deriv (by simp only [id]; ring)
  have h2 : deriv (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t))
      = fun t => a * lam * Real.exp (lam*t) + b * (-lam) * Real.exp (-lam*t) := by
    funext t; exact (h1 t).deriv
  have h3 : HasDerivAt (fun t : ℝ => a * lam * Real.exp (lam*t) + b * (-lam) * Real.exp (-lam*t))
      (a * lam * lam * Real.exp (lam*x) + b * (-lam) * (-lam) * Real.exp (-lam*x)) x := by
    have e1 := ((hasDerivAt_id x).const_mul lam).exp.const_mul (a * lam)
    have e2 := ((hasDerivAt_id x).const_mul (-lam)).exp.const_mul (b * (-lam))
    exact (e1.add e2).congr_deriv (by simp only [id]; ring)
  rw [h2, h3.deriv]
  ring
