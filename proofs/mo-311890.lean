import OMAStatements.S_mo_311890
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- Problem: Analytic continuation of an NLS soliton
-- Upstream: formal-conjectures statements/mo-311890.lean:0 (declaration OMA.S_mo_311890.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  have hc : ∀ x, 0 < Real.cosh x := Real.cosh_pos
  have h1 : ∀ x, HasDerivAt OMA.S_mo_311890.Q (-(Real.sinh x) / (Real.cosh x)^2) x := by
    intro x
    have := (Real.hasDerivAt_cosh x).inv (hc x).ne'
    exact this.congr_deriv (by ring)
  have h1' : deriv OMA.S_mo_311890.Q = fun x => -(Real.sinh x) / (Real.cosh x)^2 :=
    funext fun x => (h1 x).deriv
  have h2 : ∀ x, HasDerivAt (fun x => -(Real.sinh x) / (Real.cosh x)^2)
      ((Real.cosh x ^ 2 - 2) / Real.cosh x ^ 3) x := by
    intro x
    have a := ((Real.hasDerivAt_sinh x).neg).div ((Real.hasDerivAt_cosh x).pow 2) (pow_pos (hc x) 2).ne'
    refine a.congr_deriv ?_
    have := hc x
    have e : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by nlinarith [Real.cosh_sq x]
    simp only [Pi.neg_apply, Pi.pow_apply]
    push_cast
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    nlinarith [e]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.contDiff_cosh.inv (fun x => (hc x).ne')
  · intro x
    rw [h1']
    rw [(h2 x).deriv]
    have := hc x
    simp only [OMA.S_mo_311890.Q]
    field_simp
    ring
  · rw [h1']; simp
  · intro x; exact inv_pos.2 (hc x)
  · have ht : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (fun x => ?_) (Real.tendsto_exp_atTop.atTop_div_const (two_pos : (0:ℝ) < 2))
      rw [Real.cosh_eq]; nlinarith [Real.exp_pos (-x)]
    exact tendsto_inv_atTop_zero.comp ht
