import OMAStatements.S_mo_57310

open OMA.S_mo_57310 in
theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  have hab2 : ∀ p : ℤ × ℤ, (a * b^2) p = (p.1 - 1, p.2 - 1) := by
    intro ⟨x, y⟩
    simp [a, b, pow_two, Equiv.Perm.mul_apply]
    all_goals try (constructor <;> ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩ <;> simp [a, pow_two, Equiv.Perm.mul_apply]
  · ext ⟨x, y⟩ <;> simp [b, pow_succ, Equiv.Perm.mul_apply] <;> ring
  · ext ⟨x, y⟩ <;> simp [a, b, pow_succ, Equiv.Perm.mul_apply] <;> ring
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hab2]
      ext <;> simp <;> ring
