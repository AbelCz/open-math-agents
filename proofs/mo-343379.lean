import OMAStatements.S_mo_343379
import Mathlib

open OMA.S_mo_343379 in
theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  constructor
  · intro h
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    have := Finset.card_le_one.mp (h (f x)) x (by simp) y (by simp [hxy])
    exact this
  · intro h y
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact h.1 (ha.trans hb.symm)
