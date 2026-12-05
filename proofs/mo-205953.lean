import OMAStatements.S_mo_205953

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  have hmono : StrictMono (fun n : ℕ => 2 * n ^ 3 + 1) := by
    intro a b h
    have := Nat.pow_lt_pow_left h (by norm_num : (3:ℕ) ≠ 0)
    show 2 * a ^ 3 + 1 < 2 * b ^ 3 + 1
    omega
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_205953.values
    rw [Finset.card_image_of_injective _ hmono.injective]
    simp
  · intro n
    exact hmono.le_iff_le
