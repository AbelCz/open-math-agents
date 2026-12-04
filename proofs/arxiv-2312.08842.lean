import OMAStatements.S_arxiv_2312_08842

namespace Fab4AJ
open Finset

theorem offdiag (n : ℕ) (s : Fin n → ℂ) (hs : Function.Injective s) :
    ∑ i, ∑ j ∈ univ.erase i, s i / (s i - s j) = (n : ℂ) * (n - 1) / 2 := by
  have hswap : ∑ i, ∑ j ∈ univ.erase i, s i / (s i - s j) =
      ∑ i, ∑ j ∈ univ.erase i, s j / (s j - s i) := by
    rw [Finset.sum_comm' (s' := fun j => univ.erase j) (t' := univ)]
    intro x y
    simp only [mem_univ, mem_erase, ne_eq, and_true, true_and]
    exact ⟨fun h => fun h' => h h'.symm, fun h => fun h' => h h'.symm⟩
  have h2 : ∑ i, ∑ j ∈ univ.erase i, s i / (s i - s j) +
      ∑ i, ∑ j ∈ univ.erase i, s j / (s j - s i) = (n : ℂ) * (n - 1) := by
    rw [← Finset.sum_add_distrib]
    have : ∀ i ∈ (univ : Finset (Fin n)), (∑ j ∈ univ.erase i, s i / (s i - s j) +
        ∑ j ∈ univ.erase i, s j / (s j - s i)) = (n : ℂ) - 1 := by
      intro i _
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j ∈ univ.erase i, s i / (s i - s j) + s j / (s j - s i) = 1 := by
        intro j hj
        have hne : s i ≠ s j := fun h => (Finset.ne_of_mem_erase hj) (hs h).symm
        have h3 : s i - s j ≠ 0 := sub_ne_zero.mpr hne
        have h4 : s j - s i ≠ 0 := sub_ne_zero.mpr hne.symm
        field_simp
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_erase_eq_sub (mem_univ i)]
      simp
    rw [Finset.sum_congr rfl this]
    simp
    ring
  rw [← hswap] at h2
  linear_combination h2 / 2

theorem cross (d₀ d₁ : ℕ) (s : Fin d₀ → ℂ) (t : Fin d₁ → ℂ) (hst : ∀ i j, s i ≠ t j) :
    ∑ i, ∑ j, s i / (s i - t j) + ∑ j, ∑ i, t j / (t j - s i) = (d₀ : ℂ) * d₁ := by
  rw [Finset.sum_comm (f := fun j i => t j / (t j - s i)), ← Finset.sum_add_distrib]
  have : ∀ i ∈ (univ : Finset (Fin d₀)), (∑ j, s i / (s i - t j) + ∑ j, t j / (t j - s i))
      = (d₁ : ℂ) := by
    intro i _
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ j ∈ (univ : Finset (Fin d₁)), s i / (s i - t j) + t j / (t j - s i) = 1 := by
      intro j _
      have h3 : s i - t j ≠ 0 := sub_ne_zero.mpr (hst i j)
      have h4 : t j - s i ≠ 0 := sub_ne_zero.mpr (hst i j).symm
      field_simp
      ring
    rw [Finset.sum_congr rfl h1]
    simp
  rw [Finset.sum_congr rfl this]
  simp

end Fab4AJ

open Fab4AJ Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro d₀ d₁ m l s t hs ht hst hs0 hs1 ht0 h1 h2
  intro k r
  have keyS : ∀ i ∈ (univ : Finset (Fin d₀)), (1 / 2 : ℂ) * (s i / (s i - 1)) + m +
      ∑ j, s i / (s i - t j) - ∑ j ∈ univ.erase i, s i / (s i - s j) = 0 := by
    intro i _
    have e1 : s i * (m / s i) = m := by
      have := hs0 i
      field_simp
    have key : (1 / 2 : ℂ) * (s i / (s i - 1)) + m +
        ∑ j, s i / (s i - t j) - ∑ j ∈ univ.erase i, s i / (s i - s j) =
        s i * ((1 / 2) / (s i - 1) + m / s i +
          (∑ j, 1 / (s i - t j)) - (∑ j ∈ univ.erase i, 1 / (s i - s j))) := by
      rw [mul_sub, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_one_div]
      rw [e1]
      ring
    rw [key, h1 i, mul_zero]
  have keyT : ∀ j ∈ (univ : Finset (Fin d₁)), l +
      ∑ i, t j / (t j - s i) - ∑ i ∈ univ.erase j, t j / (t j - t i) = 0 := by
    intro j _
    have e1 : t j * (l / t j) = l := by
      have := ht0 j
      field_simp
    have key : l + ∑ i, t j / (t j - s i) - ∑ i ∈ univ.erase j, t j / (t j - t i) =
        t j * (l / t j + (∑ i, 1 / (t j - s i)) - (∑ i ∈ univ.erase j, 1 / (t j - t i))) := by
      rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_one_div]
      rw [e1]
    rw [key, h2 j, mul_zero]
  have sumS := Finset.sum_eq_zero keyS
  have sumT := Finset.sum_eq_zero keyT
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sumS sumT
  have hA := offdiag d₀ s hs
  have hB := offdiag d₁ t ht
  have hC := cross d₀ d₁ s t hst
  rw [hA] at sumS
  rw [hB] at sumT
  linear_combination 2 * sumS + 2 * sumT - 2 * hC
