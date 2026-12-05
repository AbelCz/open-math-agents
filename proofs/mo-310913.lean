import OMAStatements.S_mo_310913
import Mathlib

open OMA.S_mo_310913 in
theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  intro p D hp hp1 hD
  refine ⟨?_, ?_⟩
  · rintro a b c d ⟨ha, hb, hc, hd, h1, h2, h3, h4⟩
    refine mul_le_mul_of_nonneg_left ?_ hD
    rw [abs_le]
    constructor <;> linarith
  · rcases le_total (1/2) p with h | h
    · refine ⟨1/2, 0, p - 1/2, 1 - p, ⟨by norm_num, le_refl _, by linarith, by linarith, by norm_num, by ring, by ring, by ring⟩, ?_⟩
      rw [abs_of_nonneg (by linarith)]; ring
    · refine ⟨p, 1/2 - p, 0, 1/2, ⟨by linarith, by linarith, le_refl _, by norm_num, by ring, by norm_num, by ring, by ring⟩, ?_⟩
      rw [abs_of_nonpos (by linarith)]; ring
