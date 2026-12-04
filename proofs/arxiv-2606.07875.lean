import OMAStatements.S_arxiv_2606_07875
import Mathlib

-- Credit: @AbelCz (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_07875.main := by
  intro H _ _ _ S S₀ ρ η hρ h0 hη
  have part1 : ∀ v, (max (Real.sqrt ρ - η) 0) ^ 2 * ‖v‖ ^ 2 ≤ ‖S v‖ ^ 2 := by
    intro v
    have hsq : Real.sqrt ρ * ‖v‖ ≤ ‖S₀ v‖ := by
      by_contra hc
      push_neg at hc
      have h1 : (Real.sqrt ρ * ‖v‖) ^ 2 = ρ * ‖v‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hρ.le]
      have := h0 v
      nlinarith [norm_nonneg (S₀ v), norm_nonneg v, Real.sqrt_nonneg ρ]
    have hd : ‖(S - S₀) v‖ ≤ η * ‖v‖ :=
      ((S - S₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg v))
    have hS : ‖S₀ v‖ - η * ‖v‖ ≤ ‖S v‖ := by
      have : S₀ v = S v - (S - S₀) v := by simp
      have h2 : ‖S₀ v‖ ≤ ‖S v‖ + ‖(S - S₀) v‖ := by
        calc ‖S₀ v‖ = ‖S v - (S - S₀) v‖ := by rw [← this]
          _ ≤ ‖S v‖ + ‖(S - S₀) v‖ := norm_sub_le _ _
      linarith
    have hm : (max (Real.sqrt ρ - η) 0) * ‖v‖ ≤ ‖S v‖ := by
      rcases le_total (Real.sqrt ρ - η) 0 with h | h
      · rw [max_eq_right h]; simpa using norm_nonneg (S v)
      · rw [max_eq_left h]; nlinarith
    calc (max (Real.sqrt ρ - η) 0) ^ 2 * ‖v‖ ^ 2 = ((max (Real.sqrt ρ - η) 0) * ‖v‖) ^ 2 := by ring
      _ ≤ ‖S v‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg (le_max_right _ _) (norm_nonneg v)) hm 2
  refine ⟨part1, fun hlt => ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have := part1 v
  rw [hv, norm_zero, max_eq_left (by linarith)] at this
  have hpos : 0 < (Real.sqrt ρ - η) ^ 2 := by
    have : 0 < Real.sqrt ρ - η := by linarith
    positivity
  have : ‖v‖ ^ 2 ≤ 0 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  simpa using this
