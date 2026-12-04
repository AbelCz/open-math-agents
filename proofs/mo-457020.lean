import OMAStatements.S_mo_457020
import Mathlib

open Topology Filter

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1) _ (by norm_num)
    Set.right_mem_uIcc
  apply Asymptotics.IsBigO.of_bound (5 / 2 * 2 ^ (2 * k + 1))
  have hmem : Set.Ioo (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hmem] with x hx1 hx
  have hx1' : x ≠ 1 := hx1
  obtain ⟨hxl, hxu⟩ := hx
  have hx0 : 0 < x := by linarith
  have h2x : (1 : ℝ) ≤ (2 * x) ^ (2 * k + 1) := one_le_pow₀ (by linarith)
  have habs : |1 - x ^ 2| = |x - 1| * (x + 1) := by
    rw [show 1 - x ^ 2 = -((x - 1) * (x + 1)) by ring, abs_neg, abs_mul,
      abs_of_pos (by linarith : 0 < x + 1)]
  have hd : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hx1')
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_div, abs_pow, abs_of_pos hx0, habs,
    inv_eq_one_div, ← mul_div_assoc, div_le_div_iff₀ hd (by positivity)]
  have key : x + 1 ≤ 5 / 2 * (2 ^ (2 * k + 1) * x ^ (2 * k + 1)) := by
    rw [← mul_pow]; linarith
  have := mul_le_mul_of_nonneg_left key hd.le
  nlinarith
