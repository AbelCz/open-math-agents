import OMAStatements.S_mo_369505
import Mathlib

-- Problem: Representing iteration of a function in PA
-- Upstream: formal-conjectures statements/mo-369505.lean:0 (declaration OMA.S_mo_369505.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  classical
  refine ⟨fun p => if p.natDegree = 0 then C ((2 : ℤ) ^ (p.coeff 0).toNat) else 0, ?_, ?_, ?_⟩
  · intro p hp
    by_cases h : p.natDegree = 0
    · simp only [h, if_true]
      right
      rw [leadingCoeff_C]
      exact pow_pos (by norm_num) _
    · simp only [h, if_false]
      left; rfl
  · simp
  · intro p hp
    have e : p + 1 = p + C 1 := by simp
    by_cases h : p.natDegree = 0
    · obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨p.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero h⟩
      have hc : 0 ≤ c := by
        rcases hp with h0 | h0
        · have := congrArg (fun q => q.coeff 0) h0
          simp at this; omega
        · rw [leadingCoeff_C] at h0; omega
      have h1 : (C c + 1 : ℤ[X]) = C (c + 1) := by simp
      have : (c + 1).toNat = c.toNat + 1 := by omega
      rw [h1]
      simp only [natDegree_C, if_true, coeff_C_zero, this, pow_succ]
      rw [map_mul]; simp; ring
    · have h2 : (p + 1).natDegree ≠ 0 := by
        rw [e, Polynomial.natDegree_add_C]; exact h
      simp [h, h2]
