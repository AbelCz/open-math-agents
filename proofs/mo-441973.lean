import OMAStatements.S_mo_441973
import Mathlib

open OMA.S_mo_441973 in
theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · have h : HasDerivAt (fun x : ℝ => (0 : ℝ) ^ 2 - x ^ 2 * (x - 1)) (0 - (2 * (0:ℝ) * ((0:ℝ) - 1) + (0:ℝ) ^ 2 * 1)) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (0:ℝ)) 0 := by simpa using hasDerivAt_pow 2 (0:ℝ)
      have h2 : HasDerivAt (fun x : ℝ => x - 1) 1 0 := (hasDerivAt_id (0:ℝ)).sub_const 1
      exact (hasDerivAt_const (0:ℝ) ((0:ℝ) ^ 2)).sub (h1.mul h2)
    simpa using h
  · have h : HasDerivAt (fun y : ℝ => y ^ 2 - (0 : ℝ) ^ 2 * (0 - 1)) (2 * (0:ℝ)) 0 := by
      simpa using (hasDerivAt_pow 2 (0:ℝ)).sub_const ((0 : ℝ) ^ 2 * (0 - 1))
    simpa using h
