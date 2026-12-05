import OMAStatements.S_mo_239319

-- Problem: Green's Function for a Kernel with Symmetric Fourier Transform $\nabla^2-x^2$
-- Upstream: formal-conjectures statements/mo-239319.lean:0 (declaration OMA.S_mo_239319.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  have hg : ∀ x, HasDerivAt OMA.S_mo_239319.g (-x * OMA.S_mo_239319.g x) x := by
    intro x
    have h : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x :=
      (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by simp)
    exact h.exp.congr_deriv (by simp only [OMA.S_mo_239319.g]; ring)
  have key : ∀ c x : ℝ, deriv (deriv (fun t => OMA.S_mo_239319.g t * c)) x =
      (x ^ 2 - 1) * OMA.S_mo_239319.g x * c := by
    intro c x
    have e1 : deriv (fun t => OMA.S_mo_239319.g t * c) = fun t => -t * OMA.S_mo_239319.g t * c := by
      funext t; exact ((hg t).mul_const c).deriv
    rw [e1]
    have : HasDerivAt (fun t => -t * OMA.S_mo_239319.g t * c)
        ((-1 * OMA.S_mo_239319.g x + -x * (-x * OMA.S_mo_239319.g x)) * c) x :=
      ((hasDerivAt_neg x).mul (hg x)).mul_const c
    rw [this.deriv]; ring
  intro x y z
  have e1 : (fun t => OMA.S_mo_239319.F t y z) = fun t => OMA.S_mo_239319.g t * (OMA.S_mo_239319.g y * OMA.S_mo_239319.g z) := by
    funext t; simp [OMA.S_mo_239319.F]; ring
  have e2 : (fun t => OMA.S_mo_239319.F x t z) = fun t => OMA.S_mo_239319.g t * (OMA.S_mo_239319.g x * OMA.S_mo_239319.g z) := by
    funext t; simp [OMA.S_mo_239319.F]; ring
  have e3 : (fun t => OMA.S_mo_239319.F x y t) = fun t => OMA.S_mo_239319.g t * (OMA.S_mo_239319.g x * OMA.S_mo_239319.g y) := by
    funext t; simp [OMA.S_mo_239319.F]; ring
  rw [e1, e2, e3, key, key, key]
  simp only [OMA.S_mo_239319.F]; ring

