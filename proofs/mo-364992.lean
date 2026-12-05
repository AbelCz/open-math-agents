import OMAStatements.S_mo_364992
import Mathlib

open OMA.S_mo_364992 in
theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d ^ 2 / 4 := by nlinarith
  have hs : 0 < Real.sqrt (1 - d ^ 2 / 4) := Real.sqrt_pos.mpr hpos
  have hs2 : Real.sqrt (1 - d ^ 2 / 4) ^ 2 = 1 - d ^ 2 / 4 := Real.sq_sqrt hpos.le
  refine ⟨hs, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = d / 2 := by
      have : d * (2 * x - d) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hd.ne'
      · linarith
    refine ⟨hx, ?_⟩
    have : (y - Real.sqrt (1 - d ^ 2 / 4)) * (y + Real.sqrt (1 - d ^ 2 / 4)) = 0 := by
      rw [hx] at h1; nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · rintro ⟨hx, hy⟩
    have hy2 : y ^ 2 = 1 - d ^ 2 / 4 := by
      rcases hy with h | h <;> rw [h] <;> nlinarith
    subst hx
    constructor <;> nlinarith
