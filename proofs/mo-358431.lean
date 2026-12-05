import OMAStatements.S_mo_358431

-- Problem: Explicit check of the invariance of the Weil-Petersson form
-- Upstream: formal-conjectures statements/mo-358431.lean:0 (declaration OMA.S_mo_358431.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open OMA.S_mo_358431

theorem son44_core (k ell tau : ℝ) (hk : 0 < k) (hl : 0 < ell) (ht : 0 < tau) :
    deriv (fun x ↦ newLength k x tau) ell * deriv (fun y ↦ newTwist k ell y) tau -
      deriv (fun y ↦ newLength k ell y) tau * deriv (fun x ↦ newTwist k x tau) ell = 1 := by
  have hs : 0 < Real.sinh (ell / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hW : 0 < Real.sinh (tau / 2) := Real.sinh_pos_iff.mpr (by positivity)
  set s := Real.sinh (ell / 2) with hs_def
  set C := Real.cosh (ell / 2) with hC_def
  set w := Real.cosh (tau / 2) with hw_def
  set W := Real.sinh (tau / 2) with hW_def
  have hCs : C ^ 2 = 1 + s ^ 2 := by rw [hC_def, hs_def]; nlinarith [Real.cosh_sq (ell / 2)]
  have hwW : w ^ 2 = 1 + W ^ 2 := by rw [hw_def, hW_def]; nlinarith [Real.cosh_sq (tau / 2)]
  have hw0 : 0 < w := Real.cosh_pos _
  have hC0 : 0 < C := Real.cosh_pos _
  set r1 := Real.sqrt (s ^ 2 + k) with hr1_def
  have hr1sq : r1 ^ 2 = s ^ 2 + k := Real.sq_sqrt (by positivity)
  have hr1 : 0 < r1 := Real.sqrt_pos.mpr (by positivity)
  -- the length argument
  set a := w * r1 / s with ha_def
  have hA : lengthArgument k ell tau = a := rfl
  have ha2 : a ^ 2 - 1 = (W ^ 2 * s ^ 2 + w ^ 2 * k) / s ^ 2 := by
    rw [ha_def]; field_simp; nlinarith [hr1sq, hwW]
  have hq : 0 < a ^ 2 - 1 := by rw [ha2]; positivity
  have ha1 : 1 < a := by
    have ha0 : 0 < a := by positivity
    nlinarith
  set r2 := Real.sqrt (a ^ 2 - 1) with hr2_def
  set r3 := Real.sqrt (a ^ 2 - 1 + k) with hr3_def
  have hr2 : 0 < r2 := Real.sqrt_pos.mpr hq
  have hr3 : 0 < r3 := Real.sqrt_pos.mpr (by positivity)
  have hr2sq : r2 ^ 2 = a ^ 2 - 1 := Real.sq_sqrt hq.le
  have hr3sq : r3 ^ 2 = a ^ 2 - 1 + k := Real.sq_sqrt (by positivity)
  have hga : twistScale k a = r2 / r3 := rfl
  set b := C * (r2 / r3) with hb_def
  have e1 : s ^ 2 * (a ^ 2 - 1) = W ^ 2 * s ^ 2 + w ^ 2 * k := by
    rw [ha2]; field_simp
  have num : C ^ 2 * r2 ^ 2 - r3 ^ 2 = W ^ 2 * r1 ^ 2 := by
    rw [hCs, hr3sq, hr2sq, hr1sq]
    linear_combination e1 + k * hwW
  have hb2 : b ^ 2 - 1 = W ^ 2 * r1 ^ 2 / r3 ^ 2 := by
    rw [← num, hb_def]
    have : r3 ^ 2 ≠ 0 := by positivity
    field_simp
  have hb0 : 0 < b := by positivity
  have hbpos : 0 < b ^ 2 - 1 := by rw [hb2]; positivity
  have hb1 : 1 < b := by nlinarith
  have hrb : Real.sqrt (b ^ 2 - 1) = W * r1 / r3 := by
    rw [hb2, show W ^ 2 * r1 ^ 2 / r3 ^ 2 = (W * r1 / r3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hAt : HasDerivAt (fun y => lengthArgument k ell y) (W / 2 * r1 / s) tau := by
    have h := (((hasDerivAt_id tau).div_const 2).cosh.mul_const r1).div_const s
    have e : (fun y => lengthArgument k ell y) = fun y => Real.cosh (id y / 2) * r1 / s := by
      funext y; rfl
    rw [e]
    refine h.congr_deriv ?_
    simp only [id, hW_def]
    ring
  have hAlD : DifferentiableAt ℝ (fun x => lengthArgument k x tau) ell := by
    unfold lengthArgument
    have h1 : DifferentiableAt ℝ (fun x : ℝ => Real.sinh (x / 2)) ell := by fun_prop
    have h2 : DifferentiableAt ℝ (fun x : ℝ => Real.sqrt (Real.sinh (x / 2) ^ 2 + k)) ell := by
      apply DifferentiableAt.sqrt (by fun_prop)
      positivity
    exact (h2.const_mul _).div h1 hs.ne'
  obtain ⟨Al, hAl⟩ : ∃ Al, HasDerivAt (fun x => lengthArgument k x tau) Al ell :=
    ⟨_, hAlD.hasDerivAt⟩
  have hgD : DifferentiableAt ℝ (twistScale k) a := by
    unfold twistScale
    refine DifferentiableAt.div ?_ ?_ ?_
    · exact DifferentiableAt.sqrt (by fun_prop) hq.ne'
    · exact DifferentiableAt.sqrt (by fun_prop) (by positivity)
    · exact hr3.ne'
  obtain ⟨G, hG⟩ : ∃ G, HasDerivAt (twistScale k) G a := ⟨_, hgD.hasDerivAt⟩
  have hBt : HasDerivAt (fun y => Real.cosh (ell / 2) * twistScale k (lengthArgument k ell y))
      (C * (G * (W / 2 * r1 / s))) tau := ((show HasDerivAt (twistScale k) G (lengthArgument k ell tau) from hG).comp tau hAt).const_mul C
  have hBl : HasDerivAt (fun x => Real.cosh (x / 2) * twistScale k (lengthArgument k x tau))
      (s * (1 / 2) * twistScale k a + C * (G * Al)) ell := by
    have hc : HasDerivAt (fun x : ℝ => Real.cosh (x / 2)) (s * (1 / 2)) ell := by
      have := ((hasDerivAt_id ell).div_const 2).cosh
      simpa [id] using this
    have hG1 : HasDerivAt (twistScale k) G (lengthArgument k ell tau) := hG
    have hcomp : HasDerivAt (fun x => twistScale k (lengthArgument k x tau)) (G * Al) ell :=
      HasDerivAt.comp (h₂ := twistScale k) (h := fun x => lengthArgument k x tau) ell hG1 hAl
    exact hc.mul hcomp
  have hb1' : b ∈ Set.Ioi 1 := hb1
  have ha1' : a ∈ Set.Ioi 1 := ha1
  have hLt : HasDerivAt (fun y => newLength k ell y) (2 * ((Real.sqrt (a ^ 2 - 1))⁻¹ * (W / 2 * r1 / s))) tau :=
    ((show HasDerivAt Real.arcosh _ (lengthArgument k ell tau) from Real.hasDerivAt_arcosh ha1').comp tau hAt).const_mul 2
  have hLl : HasDerivAt (fun x => newLength k x tau) (2 * ((Real.sqrt (a ^ 2 - 1))⁻¹ * Al)) ell :=
    by
    have h1 : HasDerivAt Real.arcosh (Real.sqrt (a ^ 2 - 1))⁻¹ (lengthArgument k ell tau) :=
      Real.hasDerivAt_arcosh ha1'
    have h2 : HasDerivAt (fun x => Real.arcosh (lengthArgument k x tau))
        ((Real.sqrt (a ^ 2 - 1))⁻¹ * Al) ell :=
      HasDerivAt.comp (h₂ := Real.arcosh) (h := fun x => lengthArgument k x tau) ell h1 hAl
    exact h2.const_mul 2
  have hTt : HasDerivAt (fun y => newTwist k ell y)
      (-2 * ((Real.sqrt (b ^ 2 - 1))⁻¹ * (C * (G * (W / 2 * r1 / s))))) tau :=
    ((Real.hasDerivAt_arcosh hb1').comp tau hBt).const_mul (-2)
  have hTl : HasDerivAt (fun x => newTwist k x tau)
      (-2 * ((Real.sqrt (b ^ 2 - 1))⁻¹ * (s * (1 / 2) * twistScale k a + C * (G * Al)))) ell :=
    ((Real.hasDerivAt_arcosh hb1').comp ell hBl).const_mul (-2)
  rw [hLl.deriv, hTt.deriv, hLt.deriv, hTl.deriv, hrb, hga]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_358431.main := by
  intro ell₀ ell tau _ hl ht
  intro k
  have hk : 0 < k := by
    have := Real.cosh_pos (ell₀ / 2)
    show 0 < (1 + Real.cosh (ell₀ / 2)) / 2
    positivity
  exact son44_core k ell tau hk hl ht
