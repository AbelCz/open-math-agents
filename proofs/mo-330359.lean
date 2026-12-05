import OMAStatements.S_mo_330359
import Mathlib

-- Problem: What properties characterize the function $L(x) = x+\exp(x) \log(x)$?
-- Upstream: formal-conjectures statements/mo-330359.lean:0 (declaration OMA.S_mo_330359.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by
  intro f f' f'' hf
  open Real in
  have hLp : ∀ x : ℝ, 0 < x → HasDerivAt OMA.S_mo_330359.L
      (1 + exp x * log x + exp x / x) x := by
    intro x hx
    have := HasDerivAt.add (hasDerivAt_id x) (HasDerivAt.mul (Real.hasDerivAt_exp x) (Real.hasDerivAt_log hx.ne'))
    refine this.congr_deriv ?_
    try simp only [id]
    field_simp
    ring
  open Real in
  have hLpp : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => 1 + exp x * log x + exp x / x)
      (exp x * log x + 2 * exp x / x - exp x / x ^ 2) x := by
    intro x hx
    have h1 := HasDerivAt.add (HasDerivAt.add (hasDerivAt_const x (1:ℝ)) (HasDerivAt.mul (Real.hasDerivAt_exp x) (Real.hasDerivAt_log hx.ne')))
      (HasDerivAt.div (Real.hasDerivAt_exp x) (hasDerivAt_id x) hx.ne')
    refine h1.congr_deriv ?_
    try simp only [id]
    field_simp; ring
  constructor
  · rintro ⟨hode, hf1, hf2⟩
    have hf'1 : f' 1 = Real.exp 1 + 1 := by
      have := hode 1 one_pos
      rw [hf1, hf2] at this; linarith
    have hp : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => Real.exp (-x) * (f x - x))
        (Real.exp (-x) * (f' x - 1 - (f x - x))) x := by
      intro x hx
      have h := HasDerivAt.mul (HasDerivAt.exp (HasDerivAt.neg (hasDerivAt_id x)))
        (HasDerivAt.sub (hf x hx).1 (hasDerivAt_id x))
      refine h.congr_deriv ?_
      try simp only [Pi.neg_apply, Pi.sub_apply, id_eq, id]
      ring
    have hq : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => x * (Real.exp (-x) * (f' x - 1 - (f x - x)))) 0 x := by
      intro x hx
      have h2 : HasDerivAt (fun x => Real.exp (-x) * (f' x - 1 - (f x - x)))
          (Real.exp (-x) * (-1) * (f' x - 1 - (f x - x)) + Real.exp (-x) * (f'' x - 0 - (f' x - 1))) x := by
        refine HasDerivAt.mul (HasDerivAt.exp (HasDerivAt.neg (hasDerivAt_id x)))
          (HasDerivAt.sub (HasDerivAt.sub (hf x hx).2 (hasDerivAt_const x (1:ℝ)))
            (HasDerivAt.sub (hf x hx).1 (hasDerivAt_id x))) |>.congr_deriv ?_
        try simp only [Pi.neg_apply, Pi.sub_apply, id_eq, id]
      refine (HasDerivAt.mul (hasDerivAt_id x) h2).congr_deriv ?_
      have := hode x hx
      have e : Real.exp (-x) * (x * f'' x - (2 * x - 1) * f' x + (x - 1) * f x) = Real.exp (-x) * (x ^ 2 - 3 * x + 1) := by rw [this]
      simp only [id]
      linear_combination e
    have hc : ∀ x : ℝ, 0 < x → x * (Real.exp (-x) * (f' x - 1 - (f x - x))) = 1 := by
      intro x hx
      have := IsOpen.is_const_of_deriv_eq_zero (f := fun x : ℝ => x * (Real.exp (-x) * (f' x - 1 - (f x - x))))
        (s := Set.Ioi 0) isOpen_Ioi (isPreconnected_Ioi)
        (fun x hx => (hq x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by simp [(hq x hx).deriv]) (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr one_pos)
      rw [this]
      simp [hf1, hf'1, ← Real.exp_add]
    have hu : ∀ x : ℝ, 0 < x → Real.exp (-x) * (f x - x) = Real.log x := by
      have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => Real.exp (-x) * (f x - x) - Real.log x) 0 x := by
        intro x hx
        refine ((hp x hx).sub (Real.hasDerivAt_log hx.ne')).congr_deriv ?_
        have := hc x hx
        field_simp
        linarith
      intro x hx
      have := IsOpen.is_const_of_deriv_eq_zero (f := fun x : ℝ => Real.exp (-x) * (f x - x) - Real.log x)
        (s := Set.Ioi 0) isOpen_Ioi (isPreconnected_Ioi)
        (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by simp [(hd x hx).deriv]) (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr one_pos)
      have h := this
      simp [hf1] at h
      linarith
    intro x hx
    have := hu x hx
    simp only [OMA.S_mo_330359.L]
    have h2 : f x - x = Real.exp x * Real.log x := by
      rw [← this, ← mul_assoc, ← Real.exp_add]; simp
    linarith
  · intro hfL
    have e1 : ∀ x, 0 < x → f' x = 1 + Real.exp x * Real.log x + Real.exp x / x := by
      intro x hx
      have hev : f =ᶠ[nhds x] OMA.S_mo_330359.L :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hfL y hy
      exact ((hf x hx).1.congr_of_eventuallyEq hev.symm).unique (hLp x hx)
    have e2 : ∀ x, 0 < x → f'' x = Real.exp x * Real.log x + 2 * Real.exp x / x - Real.exp x / x ^ 2 := by
      intro x hx
      have hev : f' =ᶠ[nhds x] (fun x => 1 + Real.exp x * Real.log x + Real.exp x / x) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => e1 y hy
      exact ((hf x hx).2.congr_of_eventuallyEq hev.symm).unique (hLpp x hx)
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rw [e1 x hx, e2 x hx, hfL x hx]; simp only [OMA.S_mo_330359.L]; field_simp; ring
    · rw [hfL 1 one_pos]; simp [OMA.S_mo_330359.L]
    · rw [e2 1 one_pos]; simp; ring

