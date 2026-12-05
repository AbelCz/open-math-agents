import OMAStatements.S_mo_228713

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f h x hx
  have h1 := h 1
  have h2 := h 2
  have h4 := h 4
  have h3 : ∀ y : ZMod 5, y ≠ 0 → y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
  rcases h3 x hx with rfl | rfl | rfl | rfl
  · rfl
  · have : (2:ZMod 5) * 1 = 2 := by decide
    rw [this] at h1; exact h1
  · have e1 : (2:ZMod 5) * 4 = 3 := by decide
    have e2 : (2:ZMod 5) * 2 = 4 := by decide
    have e3 : (2:ZMod 5) * 1 = 2 := by decide
    rw [e1] at h4; rw [e2] at h2; rw [e3] at h1
    rw [h4, h2, h1]
  · have e2 : (2:ZMod 5) * 2 = 4 := by decide
    have e3 : (2:ZMod 5) * 1 = 2 := by decide
    rw [e2] at h2; rw [e3] at h1
    rw [h2, h1]
