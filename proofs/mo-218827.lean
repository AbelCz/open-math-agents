import OMAStatements.S_mo_218827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps hs hsum
  have key : ∀ l : List (ℤ × ℤ), (∀ w ∈ l, w = (1,0) ∨ w = (-1,0) ∨ w = (0,1) ∨ w = (0,-1)) →
      ((l.map (fun v => v.1 + v.2)).sum - (l.length : ℤ)) % 2 = 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons w r ihr =>
      have hw := hl w (by simp)
      have hr : ∀ x ∈ r, x = (1,0) ∨ x = (-1,0) ∨ x = (0,1) ∨ x = (0,-1) :=
        fun x hx => hl x (by simp [hx])
      have h1 := ihr hr
      have hw' : w.1 + w.2 = 1 ∨ w.1 + w.2 = -1 := by
        rcases hw with rfl | rfl | rfl | rfl <;> simp
      rw [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      omega
  have := key steps hs
  omega
