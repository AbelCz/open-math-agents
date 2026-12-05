import OMAStatements.S_mo_316726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  refine ⟨fun l m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, v, hu, hv, h1, h2⟩
    subst h1
    exact (mul_left_cancel₀ hu (by linear_combination h2) : l = m)
  · rintro rfl
    exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by ring⟩
  · intro l u v h1 _ hu _
    subst h1
    have : v * (v - 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.mp this with h | h
    · left; exact ⟨h, h⟩
    · right; exact ⟨by linear_combination h, by linear_combination h⟩
