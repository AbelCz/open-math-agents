import OMAStatements.S_mo_179414
import Mathlib

open OMA.S_mo_179414

theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d h
  have q1 : (q b c d).re = 0 := rfl
  have q2 : (q b c d).imI = b := rfl
  have q3 : (q b c d).imJ = c := rfl
  have q4 : (q b c d).imK = d := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [q1, q2, q3, q4, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] <;> nlinarith
  · intro z w
    ext <;> simp [φ, q1, q2, q3, q4, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe] <;> first | ring1 | linear_combination (z.im * w.im) * h | linear_combination (-(z.im * w.im)) * h | nlinarith
  · ext <;> simp [φ, q1, q2, q3, q4, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe]
  · intro z hz
    have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this
      nlinarith
    rw [Quaternion.normSq_def']
    simp [φ, q1, q2, q3, q4, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe]
    nlinarith
