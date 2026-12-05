import OMAStatements.S_mo_402233

open OMA.S_mo_402233

theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  have hφ : φ ^ 2 = φ + 1 := by
    unfold φ
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  refine ⟨?_, ?_⟩
  · intro h
    have := h 1 le_rfl
    simp [F] at this
  · intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [F, hφ]
    | succ k hk ih =>
      have r : F (k + 1) = F k + F (k - 1) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [F, Nat.add_sub_cancel]
        rw [show j + 1 + 1 + 1 = (j + 1) + 2 by ring, Nat.fib_add_two]
        push_cast; ring
      rw [pow_succ, ih, r, Nat.add_sub_cancel]
      linear_combination (F k) * hφ
