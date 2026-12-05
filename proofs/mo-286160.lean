import OMAStatements.S_mo_286160
import Mathlib

open OMA.S_mo_286160 in
theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  rw [abs_lt] at hh
  obtain ⟨h1, h2⟩ := hh
  constructor
  · simp only [clip, clipSlope, min_def, max_def]
    split_ifs <;> first | (exfalso; linarith) | linarith | nlinarith
  · simp only [clip, clipSlope, min_def, max_def]
    split_ifs <;> first | (exfalso; linarith) | linarith | nlinarith
