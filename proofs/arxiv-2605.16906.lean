import OMAStatements.S_arxiv_2605_16906

namespace Fab4M
open OMA.S_arxiv_2605_16906 MeasureTheory

theorem tri {d : ℕ} (z a b : Fin d → ℝ) : l1Dist z b ≤ l1Dist z a + l1Dist a b := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact abs_sub_le _ _ _

theorem eq_of_zero {d : ℕ} (a b : Fin d → ℝ) (h : l1Dist a b ≤ 0) : a = b := by
  unfold l1Dist at h
  have h0 : ∑ i, |a i - b i| = 0 := le_antisymm h (Finset.sum_nonneg (fun i _ => abs_nonneg _))
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (a i - b i))).mp h0
  funext i
  have hi := this i (Finset.mem_univ i)
  exact sub_eq_zero.mp (abs_eq_zero.mp hi)

theorem core {d : ℕ} (Δ ε : ℝ) (hε : 0 < ε) (a b : Fin d → ℝ) (hΔ : l1Dist a b ≤ Δ) (h0 : 0 ≤ Δ)
    (s : Set (Fin d → ℝ)) (hs : MeasurableSet s) :
    laplaceRelease (Δ / ε) a s ≤ ENNReal.ofReal (Real.exp ε) * laplaceRelease (Δ / ε) b s := by
  have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (Real.exp ε) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le)
  by_cases hb : Δ / ε = 0
  · have hΔ0 : Δ = 0 := by
      rcases div_eq_zero_iff.mp hb with h | h
      · exact h
      · exact absurd h hε.ne'
    have hab : a = b := eq_of_zero a b (hΔ0 ▸ hΔ)
    unfold laplaceRelease
    rw [hab]
    simp only [if_pos hb]
    exact le_mul_of_one_le_left' h1
  · have hΔpos : 0 < Δ := lt_of_le_of_ne h0 (fun h => hb (by rw [← h]; simp))
    have hbpos : 0 < Δ / ε := div_pos hΔpos hε
    unfold laplaceRelease
    simp only [if_neg hb]
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    calc ∫⁻ z in s, laplaceDensity (Δ / ε) a z
        ≤ ∫⁻ z in s, ENNReal.ofReal (Real.exp ε) * laplaceDensity (Δ / ε) b z := by
          apply lintegral_mono
          intro z
          show laplaceDensity (Δ / ε) a z ≤ ENNReal.ofReal (Real.exp ε) * laplaceDensity (Δ / ε) b z
          unfold laplaceDensity
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
          apply ENNReal.ofReal_le_ofReal
          have hA : (0:ℝ) ≤ (2 * (Δ / ε))⁻¹ ^ d := by positivity
          have hkey : Real.exp (-l1Dist z a / (Δ / ε)) ≤ Real.exp ε * Real.exp (-l1Dist z b / (Δ / ε)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have ht := tri z a b
            have hq : l1Dist z b ≤ l1Dist z a + Δ := by linarith
            have hdiv : l1Dist z b / (Δ / ε) ≤ (l1Dist z a + Δ) / (Δ / ε) :=
              div_le_div_of_nonneg_right hq hbpos.le
            have he : (l1Dist z a + Δ) / (Δ / ε) = l1Dist z a / (Δ / ε) + ε := by
              field_simp
            rw [neg_div, neg_div]
            linarith
          calc (2 * (Δ / ε))⁻¹ ^ d * Real.exp (-l1Dist z a / (Δ / ε))
              ≤ (2 * (Δ / ε))⁻¹ ^ d * (Real.exp ε * Real.exp (-l1Dist z b / (Δ / ε))) :=
                mul_le_mul_of_nonneg_left hkey hA
            _ = Real.exp ε * ((2 * (Δ / ε))⁻¹ ^ d * Real.exp (-l1Dist z b / (Δ / ε))) := by ring
      _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ z in s, laplaceDensity (Δ / ε) b z :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Fab4M

open Fab4M OMA.S_arxiv_2605_16906 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16906.main := by
  intro D d adj f ε hε hb x y hxy s hs
  exact core _ ε hε (f x) (f y) (le_csSup hb (Or.inr ⟨x, y, hxy, rfl⟩))
    (le_csSup hb (Set.mem_insert 0 _)) s hs
