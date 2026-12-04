import OMAStatements.S_mo_334657
import Mathlib

-- Problem: Is there an algorithm to compute a Belyi map for the Riemann surface?
-- Upstream: formal-conjectures statements/mo-334657.lean:0 (declaration OMA.S_mo_334657.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- P' = 4 (X^5 - X)^3 (5 X^4 - 1); at 5 c^4 = 1 the value is c^4 (c^4 - 1)^4 = 256/3125.

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  have hP : ∀ c : ℂ, OMA.S_mo_334657.P.eval c = (c ^ 5 - c) ^ 4 := by
    intro c; simp [OMA.S_mo_334657.P]
  have hd : ∀ c : ℂ, (derivative OMA.S_mo_334657.P).eval c
      = 4 * (c ^ 5 - c) ^ 3 * (5 * c ^ 4 - 1) := by
    intro c; simp [OMA.S_mo_334657.P, derivative_pow]
  have hval : ∀ c : ℂ, c ^ 4 = 1 / 5 → (c ^ 5 - c) ^ 4 = 256 / 3125 := by
    intro c h4
    have : (c ^ 5 - c) ^ 4 = c ^ 4 * (c ^ 4 - 1) ^ 4 := by ring
    rw [this, h4]; norm_num
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [hd] at hc
      rw [hP]
      rcases mul_eq_zero.mp hc with h | h
      · left
        rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · rw [pow_eq_zero_iff (by norm_num)] at h'
          rw [h']; norm_num
      · right
        apply hval
        linear_combination h / 5
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [hd]; norm_num, by rw [hP]; norm_num⟩
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 5 : ℂ) (n := 4) (by norm_num)
        exact ⟨c, by rw [hd, hc]; norm_num, by rw [hP]; exact hval c hc⟩
  · intro x hx
    rw [hP]
    have : x ^ 5 - x = 1 := by linear_combination hx
    rw [this]; norm_num
