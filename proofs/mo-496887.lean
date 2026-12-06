import OMAStatements.S_mo_496887
import Mathlib

open Matrix OMA.S_mo_496887
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable def son18_v : Qubits 1 → ℂ := fun x => if x.1.val = x.2.val then 1 else 0

noncomputable def son18_rho : Matrix (Qubits 1) (Qubits 1) ℂ :=
  (1/2 : ℝ) • vecMulVec son18_v (star son18_v)

lemma son18_rho_apply (x y : Qubits 1) :
    son18_rho x y = (if x.1.val = x.2.val ∧ y.1.val = y.2.val then (1/2 : ℂ) else 0) := by
  simp only [son18_rho, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  by_cases h1 : x.1.val = x.2.val <;> by_cases h2 : y.1.val = y.2.val <;> simp [son18_v, h1, h2]

lemma son18_marg : marginal son18_rho = (1/2 : ℝ) • (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) := by
  ext a a'
  simp only [marginal, son18_rho_apply, Matrix.smul_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases a' <;> simp [Fin.sum_univ_two]

lemma son18_exp (i : Fin 3) : expectation son18_rho i = 0 := by
  fin_cases i <;>
  · simp [expectation, trace, Matrix.mul_apply, son18_rho_apply, pauli, Fin.sum_univ_two,
      Fintype.sum_prod_type]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := by
  intro h
  have hpsd : son18_rho.PosSemidef :=
    (posSemidef_vecMulVec_self_star son18_v).smul (by norm_num : (0:ℝ) ≤ 1/2)
  have htr : son18_rho.trace = 1 := by
    simp [trace, son18_rho_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hmpd : (marginal son18_rho).PosDef := by
    rw [son18_marg]
    exact Matrix.PosDef.one.smul (by norm_num : (0:ℝ) < 1/2)
  have hnorm : Real.sqrt (∑ i : Fin 3, ‖expectation son18_rho i‖ ^ 2) < ‖marginal son18_rho‖ := by
    simp only [son18_exp, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      Real.sqrt_zero]
    refine norm_pos_iff.mpr ?_
    intro h0
    have := congrFun (congrFun h0 0) 0
    rw [son18_marg] at this
    simp at this
  have hpd := h 1 son18_rho hpsd htr hmpd hnorm
  rw [posDef_iff_dotProduct_mulVec] at hpd
  have hne : (Pi.single ((0 : Fin (2^1)), (1 : Fin 2)) (1 : ℂ) : Qubits 1 → ℂ) ≠ 0 := by
    intro h0
    have := congrFun h0 ((0 : Fin (2^1)), (1 : Fin 2))
    simp at this
  have := hpd.2 hne
  simp [dotProduct, mulVec, son18_rho_apply, Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at this
