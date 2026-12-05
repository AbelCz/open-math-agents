import OMAStatements.S_mo_286515
import Mathlib

open OMA.S_mo_286515

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · have hc : ContinuousOn (F k) (Set.Icc 1 2) := by unfold F; fun_prop
    have h1 : F k 1 = -1 := by simp [F]; norm_num
    have h2 : F k 2 = 1 := by
      unfold F
      have : (2:ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
      rw [this]; ring
    have := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2) hc (by rw [h1, h2]; norm_num : (0:ℝ) ∈ Set.Ioo (F k 1) (F k 2))
    obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := this
    exact ⟨x, hx1, hx2, hx⟩
  · have hc : ContinuousOn (G k) (Set.Icc 1 2) := by unfold G; fun_prop
    have h1 : G k 1 = -1 := by simp [G]; norm_num
    have h2 : 0 < G k 2 := by
      unfold G
      have e1 : (2:ℝ) ^ (k + 4) = 2 * 2 ^ (k + 3) := by ring
      have e2 : (2:ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
      have : (1:ℝ) < 2 ^ (k + 2) := one_lt_pow₀ (by norm_num) (by omega)
      rw [e1, e2]; nlinarith
    have := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2) hc (by rw [h1]; exact ⟨by norm_num, h2⟩ : (0:ℝ) ∈ Set.Ioo (G k 1) (G k 2))
    obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := this
    exact ⟨x, hx1, hx2, hx⟩
