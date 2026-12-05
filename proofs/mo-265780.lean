import OMAStatements.S_mo_265780
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265780.main := by
  intro n hn
  refine Finset.card_nbij' Prod.fst (fun d => (d, n / d)) ?_ ?_ ?_ ?_
  · intro p hp
    exact Nat.fst_mem_divisors_of_mem_antidiagonal hp
  · intro d hd
    simp only [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hd ⊢
    exact ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hn.ne'⟩
  · intro p hp
    simp only [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨h1, _⟩ := hp
    have hp1 : p.1 ≠ 0 := by rintro h0; rw [h0] at h1; simp at h1; omega
    ext
    · rfl
    · simp only
      rw [← h1, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp1)]
  · intro d _
    rfl
