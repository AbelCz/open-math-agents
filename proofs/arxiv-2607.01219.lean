import OMAStatements.S_arxiv_2607_01219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_01219.main := by
  intro b L P Δ p hLP hΔ hev hp hb hper j hj w χ f
  have hw : ∀ m ≥ P, w (m + Δ) = w m := by
    intro m hm
    simp only [w]
    rw [hper m hm, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), hev.neg_one_zpow, mul_one]
  have split : ∀ x y z : ℤ, x ≤ y → y ≤ z →
      ∑ m ∈ Finset.Ico x z, w m = ∑ m ∈ Finset.Ico x y, w m + ∑ m ∈ Finset.Ico y z, w m := by
    intro x y z hxy hyz
    rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive x y z),
      Finset.Ico_union_Ico_eq_Ico hxy hyz]
  have one : ∀ x : ℤ, ∑ m ∈ Finset.Ico x (x + 1), w m = w x := by
    intro x
    have : Finset.Ico x (x + 1) = {x} := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [this, Finset.sum_singleton]
  have hS : ∀ a : ℤ, P ≤ a →
      ∑ m ∈ Finset.Ico a (a + Δ), w m = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    intro a ha
    induction a, ha using Int.le_induction with
    | base => rfl
    | succ a ha ih =>
      have h1 := split a (a + 1) (a + 1 + Δ) (by omega) (by omega)
      have h2 := split a (a + Δ) (a + 1 + Δ) (by omega) (by omega)
      have h3 : ∑ m ∈ Finset.Ico (a + Δ) (a + 1 + Δ), w m = w (a + Δ) := by
        rw [show a + 1 + Δ = a + Δ + 1 by ring]; exact one _
      rw [one] at h1
      rw [h3, hw a ha, ih] at h2
      linarith
  have hΔ' : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hχ : (Δ : ℚ) * χ = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    simp only [χ]
    field_simp
  have h4 := split L (j + p + 1) (j + Δ + p + 1) (by omega) (by omega)
  have h5 := hS (j + p + 1) (by omega)
  rw [show j + p + 1 + Δ = j + Δ + p + 1 by ring] at h5
  show (j : ℚ) * χ - ∑ m ∈ Finset.Ico L (j + p + 1), w m =
    ((j + Δ : ℤ) : ℚ) * χ - ∑ m ∈ Finset.Ico L (j + Δ + p + 1), w m
  rw [h4, h5, ← hχ]
  push_cast
  ring
