import OMAStatements.S_arxiv_2109_03613
import Mathlib

open OMA.S_arxiv_2109_03613 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_03613.main := by
  intro A _ a b u z hda hdb h1 h2
  have ha := hda.hasFDerivAt
  have hb := hdb.hasFDerivAt
  have k1 := (ha.add_const 1).pow 2
  have k2 := (hb.add_const 1).pow 2
  have h := (((k1.const_mul A).add (k2.const_mul (1 / 2))).sub_const (3 / 2)).sub (ha.const_mul 3)
  have e : fderiv ℝ (densityCorrection A a b) z = _ := h.fderiv
  unfold materialDeriv at *
  rw [e]
  simp only [densityCorrection, effectivePressure, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  linear_combination (2 * A * (a z + 1) - 3) * h1 + (b z + 1) * h2
