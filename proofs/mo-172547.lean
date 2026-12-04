import OMAStatements.S_mo_172547
import Mathlib

open OMA.S_mo_172547 in
theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, h⟩
  have hu : SmoothPeriodic (fun _ => (1:ℝ)) := ⟨contDiff_const, fun x => rfl⟩
  have h1u : h1 (fun _ => (1:ℝ)) = 1 := by simp [h1]
  have hd : dualSize (fun _ => (1:ℝ)) = 0 := by
    unfold dualSize
    have hset : {a : ℝ | ∃ v : ℝ → ℝ, SmoothPeriodic v ∧ h1 v ≤ 1 ∧
        a = |∫ x in (0 : ℝ)..1, deriv (fun _ => (1:ℝ)) x * deriv v x|} = {0} := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, -, -, rfl⟩
        simp
      · rintro rfl
        exact ⟨fun _ => 0, ⟨contDiff_const, fun x => rfl⟩, by simp [h1], by simp⟩
    rw [hset, csSup_singleton]
  have h2 := h _ hu
  rw [h1u, hd] at h2
  linarith
