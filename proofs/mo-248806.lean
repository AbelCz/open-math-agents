import OMAStatements.S_mo_248806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  intro wins
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rcases Nat.eq_or_lt_of_le hk with h | h
    · subst h; simp at h1
    · have e : List.count 1 [k, 1] = 1 := by simp [List.count_cons, show k ≠ 1 by omega]
      exact h2 1 h e
  · rintro ⟨h1, h2⟩
    simp at h1
  · refine ⟨by simp, ?_⟩
    intro b hb
    interval_cases b <;> simp
