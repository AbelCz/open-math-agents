import OMAStatements.S_arxiv_2008_01654
import Mathlib

open MeasureTheory Set

namespace OMA.S_arxiv_2008_01654

private lemma hI (d : ℝ) (hd : 0 < d) :
    ∫ u in Set.Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) = Real.pi := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h := Complex.betaIntegral_scaled (1 / 2) (1 / 2) hd
  rw [intervalIntegral.integral_of_le hd.le, integral_Ioc_eq_integral_Ioo] at h
  have e : ∫ u in Set.Ioo 0 d, ((u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) =
      ∫ x in Set.Ioo 0 d, (x : ℂ) ^ ((1 / 2 : ℂ) - 1) * ((d : ℂ) - x) ^ ((1 / 2 : ℂ) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
      Complex.ofReal_cpow (sub_nonneg.2 hu.2.le)]
    push_cast
    congr 2 <;> norm_num
  rw [e, h, Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)]
  have h1 : (1 / 2 : ℂ) + 1 / 2 - 1 = 0 := by norm_num
  have h2 : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
  have hg : Complex.Gamma (1 / 2) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [← Real.Gamma_one_half_eq, ← Complex.Gamma_ofReal]
    push_cast; rfl
  rw [h1, h2, Complex.cpow_zero, Complex.Gamma_one, hg, one_mul, div_one, ← Complex.ofReal_mul,
    Real.mul_self_sqrt Real.pi_pos.le]

private lemma hS (d : ℝ) : halfSpikeIntegral d = if 0 < d then Real.sqrt Real.pi else 0 := by
  unfold halfSpikeIntegral
  split_ifs with hd
  · rw [hI d hd, Real.Gamma_one_half_eq]
    rw [div_eq_iff (Real.sqrt_pos.2 Real.pi_pos).ne', Real.mul_self_sqrt Real.pi_pos.le]
  · rw [Set.Ioo_eq_empty (by linarith)]
    simp

end OMA.S_arxiv_2008_01654

open OMA.S_arxiv_2008_01654 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  intro c x t
  rw [hS, hS]
  simp only [sub_pos]
  exact ⟨trivial, trivial⟩
