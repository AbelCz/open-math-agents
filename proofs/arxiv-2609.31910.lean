import OMAStatements.S_arxiv_2609_31910

namespace Fab4AS
open Polynomial

theorem key {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (f : F) (hf : 1 < v f) (G : F[X]) (hc : ∀ i, v (G.coeff i) ≤ 1)
    (hl : v G.leadingCoeff = 1) : v (G.eval f) = v f ^ G.natDegree := by
  have hf0 : v f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
  have hlead : v (G.coeff G.natDegree * f ^ G.natDegree) = v f ^ G.natDegree := by
    rw [map_mul, map_pow]
    have : G.coeff G.natDegree = G.leadingCoeff := rfl
    rw [this, hl, one_mul]
  have hlt : v (∑ i ∈ Finset.range G.natDegree, G.coeff i * f ^ i) <
      v (G.coeff G.natDegree * f ^ G.natDegree) := by
    rw [hlead]
    apply v.map_sum_lt (pow_ne_zero _ hf0)
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    calc v (G.coeff i) * v f ^ i ≤ 1 * v f ^ i := mul_le_mul_left (hc i) _
      _ = v f ^ i := one_mul _
      _ < v f ^ G.natDegree := pow_lt_pow_right₀ hf hi
  rw [v.map_add_eq_of_lt_left hlt, hlead]

end Fab4AS

open Fab4AS Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  have hf0 : v f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf)
  constructor
  · intro G H hG hH hGl hHl
    rw [map_div₀, key v f hf G hG hGl, key v f hf H hH hHl, zpow_sub₀ hf0, zpow_natCast,
      zpow_natCast]
  · intro k _ G hdeg hmem
    obtain ⟨c, hc⟩ : ∃ c : k, (c : F) = G.aeval f := ⟨⟨_, hmem⟩, rfl⟩
    have hG0 : G ≠ 0 := by
      rintro rfl
      simp at hdeg
    have hmapdeg : (G.map (algebraMap k F)).natDegree = G.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap k F).injective G
    have hcoef : ∀ i, v ((G.map (algebraMap k F)).coeff i) ≤ 1 := by
      intro i
      rw [Polynomial.coeff_map]
      exact Valuation.IsTrivialOn.valuation_algebraMap_le_one v _
    have hlead : v (G.map (algebraMap k F)).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_map]
      exact Valuation.IsTrivialOn.eq_one _ (Polynomial.leadingCoeff_ne_zero.mpr hG0)
    have h1 := key v f hf (G.map (algebraMap k F)) hcoef hlead
    rw [Polynomial.eval_map_algebraMap, hmapdeg, ← hc] at h1
    have h2 : 1 < v f ^ G.natDegree := one_lt_pow₀ hf (by omega)
    have h3 : v (c : F) ≤ 1 := Valuation.IsTrivialOn.valuation_algebraMap_le_one v c
    rw [h1] at h3
    exact absurd h2 (not_lt.mpr h3)
