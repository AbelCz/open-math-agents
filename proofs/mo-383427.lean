import OMAStatements.S_mo_383427
import Mathlib

open OMA.S_mo_383427 in
theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x u
  set z : ℝ := (1 + x) * Real.exp (-t) - 1 with hz
  refine ⟨-(Real.exp (-t) * f z) - Real.exp (-t) * ((1 + x) * Real.exp (-t)) * f' z,
    Real.exp (-t) * f z + (1 + x) * Real.exp (-t) * (Real.exp (-t) * f' z), ?_, ?_, by ring⟩
  · have hE : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_neg t).exp using 1; ring
    have hw : HasDerivAt (fun s : ℝ => (1 + x) * Real.exp (-s) - 1)
        (-((1 + x) * Real.exp (-t))) t := by
      simpa using (hE.const_mul (1 + x)).sub_const 1
    have hfc := (hf z).scomp t hw
    have := hE.mul hfc
    have e : (fun s : ℝ => u s x) = (fun s : ℝ => Real.exp (-s)) * (f ∘ fun s : ℝ => (1 + x) * Real.exp (-s) - 1) := rfl
    rw [e]
    refine this.congr_deriv ?_
    simp only [Function.comp, smul_eq_mul, hz]
    ring
  · have hE : HasDerivAt (fun y : ℝ => (1 + y) * Real.exp (-t)) (Real.exp (-t)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).mul_const (Real.exp (-t))
    have hw : HasDerivAt (fun y : ℝ => (1 + y) * Real.exp (-t) - 1) (Real.exp (-t)) x := by
      simpa using hE.sub_const 1
    have hfc := (hf z).scomp x hw
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have := h1.mul (hfc.const_mul (Real.exp (-t)))
    have e : (fun y : ℝ => (1 + y) * u t y) = (fun y : ℝ => 1 + y) * fun y => Real.exp (-t) * (f ∘ fun y => (1 + y) * Real.exp (-t) - 1) y := rfl
    rw [e]
    refine this.congr_deriv ?_
    simp only [Function.comp, smul_eq_mul, hz]
    ring
