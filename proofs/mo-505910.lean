import OMAStatements.S_mo_505910
import Mathlib

open OMA.S_mo_505910

namespace Son18

lemma d0x2 : MvPowerSeries.pderiv ℂ 0 (x ^ 2) = 2 * x := by
  simp [x, MvPowerSeries.pderiv_X_self, Derivation.leibniz_pow]

lemma d1x2 : MvPowerSeries.pderiv ℂ 1 (x ^ 2) = 0 := by
  simp [x, MvPowerSeries.pderiv_X_of_ne, Derivation.leibniz_pow]

lemma d0y2 : MvPowerSeries.pderiv ℂ 0 (y ^ 2) = 0 := by
  simp [y, MvPowerSeries.pderiv_X_of_ne, Derivation.leibniz_pow]

lemma d1y2 : MvPowerSeries.pderiv ℂ 1 (y ^ 2) = 2 * y := by
  simp [y, MvPowerSeries.pderiv_X_self, Derivation.leibniz_pow]

lemma d0xy2 : MvPowerSeries.pderiv ℂ 0 (x * y ^ 2) = y ^ 2 := by
  rw [Derivation.leibniz, d0y2]
  simp [x, MvPowerSeries.pderiv_X_self]

lemma d1xy2 : MvPowerSeries.pderiv ℂ 1 (x * y ^ 2) = 2 * x * y := by
  rw [Derivation.leibniz, d1y2]
  simp [x, y, MvPowerSeries.pderiv_X_of_ne]
  ring


lemma m01 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  unfold minor; rw [d0x2, d1y2, d1x2, d0y2]; ring

lemma m02 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  unfold minor; rw [d0x2, d1xy2, d1x2, d0xy2]; ring

lemma m12 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  unfold minor; rw [d0y2, d1xy2, d1y2, d0xy2]; ring

lemma jac2 : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
  unfold Jac
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    exact m01
  · rintro rfl
    exact ⟨0, 1, by decide, by simp [m01]⟩

lemma jac3 : Jac ![x ^ 2, y ^ 2, x * y ^ 2] =
    Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
  unfold Jac
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact Or.inl m01
    · exact Or.inr (Or.inl m02)
    · exact Or.inr (Or.inr (by rw [m12]; ring))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, by simp [m01]⟩
    · exact ⟨0, 2, by decide, by simp [m02]⟩
    · exact ⟨1, 2, by decide, by simp [m12]⟩

end Son18

theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  refine ⟨?_, Son18.jac2, Son18.jac3, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_mono
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto
    · rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [Son18.jac2, Son18.jac3]
    refine lt_of_le_of_ne ?_ ?_
    · apply Ideal.span_mono
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      simp [hz]
    · intro h
      have hmem : (-2 * y ^ 3 : R) ∈ Ideal.span {4 * x * y} := by
        rw [h]; exact Ideal.subset_span (by simp)
      rw [Ideal.mem_span_singleton'] at hmem
      obtain ⟨r, hr⟩ := hmem
      have hxy : (4 * x * y : R) = MvPowerSeries.monomial
          (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (4 : ℂ) := by
        have h4 : (4 : R) = MvPowerSeries.monomial (0 : Fin 2 →₀ ℕ) (4 : ℂ) := by
          rw [MvPowerSeries.monomial_zero_eq_C_apply]; exact (map_ofNat MvPowerSeries.C 4).symm
        rw [h4]
        simp only [x, y, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial]
        simp
      have hy3 : (y ^ 3 : R) = MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 3) (1 : ℂ) := by
        simp only [y, MvPowerSeries.X_def, MvPowerSeries.monomial_pow]
        simp
      rw [hxy] at hr
      have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3)) hr
      rw [MvPowerSeries.coeff_mul_monomial, if_neg] at hc
      · have e : (-2 * y ^ 3 : R) = MvPowerSeries.C (-2 : ℂ) * y ^ 3 := by
          rw [map_neg, map_ofNat]
        rw [e, MvPowerSeries.coeff_C_mul, hy3, MvPowerSeries.coeff_monomial_same] at hc
        norm_num at hc
      · intro hle
        have := hle 0
        simp at this
