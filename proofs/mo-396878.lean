import OMAStatements.S_mo_396878
import Mathlib

open OMA.S_mo_396878 Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by
  refine ⟨fun x y => ?_, fun a b c d => ?_⟩
  · ext <;> simp [qmul] <;> ring
  · constructor
    · intro h
      have h0 := congrArg (fun q : H => q.re) h
      have h1 := congrArg (fun q : H => q.imI) h
      have h2 := congrArg (fun q : H => q.imJ) h
      have h3 := congrArg (fun q : H => q.imK) h
      simp [examplePoly, qmul, cplx, qi, qj, qk] at h0 h1 h2 h3
      change (-c - (c * a + -(d * b)) + -a + 0 : ℝ) = 0 at h0
      change (d - (c * b + d * a) + -b + 0 : ℝ) = 0 at h1
      change (0 - 0 + 0 + b : ℝ) = 0 at h2
      change (0 - 0 + 0 + a : ℝ) = 0 at h3
      have ha : a = 0 := by linarith
      have hb : b = 0 := by linarith
      subst ha hb
      refine ⟨rfl, rfl, ?_, ?_⟩ <;> linarith
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      have hz : ({ re := 0, imI := 0, imJ := 0, imK := 0 } : H) = 0 := rfl
      simp [examplePoly, qmul, cplx, qi, qj, qk, hz]
      ext <;> (change (0 - 0 + 0 + 0 : ℝ) = 0; norm_num)
