import OMAStatements.S_mo_57501
import Mathlib

open Quaternion OMA.S_mo_57501

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, h2, h3⟩
  have hq : q = qi * qi := by simpa using h3
  subst hq
  have hii : qi * qi = -1 := by
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> simp [qi]
  have hjj : qj * qj = -1 := by
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> simp [qj]
  have hji : (qj * qi) * (qj * qi) = -1 := by
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> simp [qi, qj]
  rw [hjj, hii, hji] at h1
  have := congrArg (fun x : Quaternion ℚ => x.re) h1
  norm_num at this
