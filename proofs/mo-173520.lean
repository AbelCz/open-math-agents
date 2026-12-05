import OMAStatements.S_mo_173520

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hab ha hb
  have h := frobeniusNumber_pair hab ha hb
  have mem : ∀ k : ℕ, k ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔ ∃ i j : ℕ, k = i * a + j * b := by
    intro k
    rw [AddSubmonoid.mem_closure_pair]
    constructor
    · rintro ⟨i, j, hij⟩; exact ⟨i, j, by simpa [smul_eq_mul] using hij.symm⟩
    · rintro ⟨i, j, hij⟩; exact ⟨i, j, by simpa [smul_eq_mul] using hij.symm⟩
  refine ⟨?_, ?_⟩
  · rw [← mem]; exact h.1
  · intro k hk
    rw [← mem]
    by_contra hn
    exact absurd (h.2 hn) (by omega)
