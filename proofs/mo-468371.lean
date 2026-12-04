import OMAStatements.S_mo_468371
import Mathlib

-- Problem: Simply connectedness of leaves of a foliation on an complex manifold
-- Upstream: formal-conjectures statements/mo-468371.lean:0 (declaration OMA.S_mo_468371.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Disproof: f = x gives U (V f) (0,0) = 1 but V (U f) (0,0) = -1.

open OMA.S_mo_468371 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  intro h
  have h1 := congrFun (h.1 (fun p => p.1) differentiable_fst) (0, 0)
  have hVf : V (fun p : ℂ × ℂ => p.1) = fun p => p.1 * Complex.exp p.2 := by
    funext p
    simp [V, dx, dy]
  have hUf : U (fun p : ℂ × ℂ => p.1) = fun p => Complex.exp p.2 := by
    funext p
    simp [U, dx]
  rw [hVf, hUf] at h1
  simp [U, V, dx, dy, Complex.deriv_exp] at h1
  norm_num at h1
