import OMAStatements.S_mo_376132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376132.main := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, contDiff_const, ?_, fun x => ⟨le_rfl, le_rfl, by simp⟩, ?_, ?_, ?_, ?_⟩
  · exact HasCompactSupport.zero
  · intro x _; simp
  · intro x _; simp
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro h
    have : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [h] at this
    simp at this
