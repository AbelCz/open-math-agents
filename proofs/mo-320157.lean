import OMAStatements.S_mo_320157

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hP he
  obtain ⟨_, _, h3⟩ := hP
  obtain ⟨n, r, h⟩ := h3 e e
  have key : ∀ k : ℕ, T^[k] (e, e) = (e, e) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact (he e).1.trans rfl
  rw [key n] at h
  exact (Prod.mk.inj h).1
