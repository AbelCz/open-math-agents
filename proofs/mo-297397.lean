import OMAStatements.S_mo_297397
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (R := ℤ) ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) ArithmeticFunction.moebius N
  rw [coe_zeta_mul_moebius] at h
  have h1 : ∑ n ∈ Finset.Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [ArithmeticFunction.one_apply_ne hb]
    · intro h; exfalso; apply h; simp; omega
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun n hn => ?_
  have : n ≠ 0 := by simp at hn; omega
  simp [OMA.S_mo_297397.M, this]
