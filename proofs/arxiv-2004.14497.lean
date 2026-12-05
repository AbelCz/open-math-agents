import OMAStatements.S_arxiv_2004_14497
import Mathlib

open Filter MeasureTheory
open scoped BigOperators

namespace OMA.S_arxiv_2004_14497

private lemma wm_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ weightMass w :=
  Finset.sum_nonneg fun i _ => abs_nonneg _

private lemma wn_nonneg {n : ℕ} (w u : Fin n → ℝ) (p : ℝ) : 0 ≤ weightedNorm w u p := by
  unfold weightedNorm
  apply Real.rpow_nonneg
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (abs_nonneg _) (wm_nonneg w)) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma key {n : ℕ} (w u v : Fin n → ℝ) (p q : ℝ) (h : p.HolderConjugate q) :
    |∑ i, w i * (u i * v i)| ≤ weightMass w * weightedNorm w u p * weightedNorm w v q := by
  rcases (wm_nonneg w).eq_or_lt with hW | hW
  · have hz : ∀ i, w i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (w i))).mp hW.symm i
        (Finset.mem_univ i)
      simpa using this
    simp [hz, ← hW]
  · set W := weightMass w with hWd
    set a : Fin n → ℝ := fun i => |w i| / W with ha
    have ha0 : ∀ i, 0 ≤ a i := fun i => div_nonneg (abs_nonneg _) hW.le
    have hp0 : p ≠ 0 := h.pos.ne'
    have hq0 : q ≠ 0 := h.symm.pos.ne'
    have H := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
      (f := fun i => a i ^ (1 / p) * |u i|) (g := fun i => a i ^ (1 / q) * |v i|) h
      (fun i _ => mul_nonneg (Real.rpow_nonneg (ha0 i) _) (abs_nonneg _))
      (fun i _ => mul_nonneg (Real.rpow_nonneg (ha0 i) _) (abs_nonneg _))
    have e1 : ∀ i, (a i ^ (1 / p) * |u i|) ^ p = a i * |u i| ^ p := by
      intro i
      rw [Real.mul_rpow (Real.rpow_nonneg (ha0 i) _) (abs_nonneg _), ← Real.rpow_mul (ha0 i),
        one_div, inv_mul_cancel₀ hp0, Real.rpow_one]
    have e2 : ∀ i, (a i ^ (1 / q) * |v i|) ^ q = a i * |v i| ^ q := by
      intro i
      rw [Real.mul_rpow (Real.rpow_nonneg (ha0 i) _) (abs_nonneg _), ← Real.rpow_mul (ha0 i),
        one_div, inv_mul_cancel₀ hq0, Real.rpow_one]
    have e3 : ∀ i, (a i ^ (1 / p) * |u i|) * (a i ^ (1 / q) * |v i|) = a i * (|u i| * |v i|) := by
      intro i
      have : a i ^ (1 / p) * a i ^ (1 / q) = a i := by
        rw [← Real.rpow_add' (ha0 i), one_div, one_div, h.inv_add_inv_eq_one, Real.rpow_one]
        rw [one_div, one_div, h.inv_add_inv_eq_one]; exact one_ne_zero
      calc (a i ^ (1 / p) * |u i|) * (a i ^ (1 / q) * |v i|)
          = (a i ^ (1 / p) * a i ^ (1 / q)) * (|u i| * |v i|) := by ring
        _ = a i * (|u i| * |v i|) := by rw [this]
    simp only [e1, e2, e3] at H
    have H' : ∑ i, a i * (|u i| * |v i|) ≤ weightedNorm w u p * weightedNorm w v q := H
    calc |∑ i, w i * (u i * v i)| ≤ ∑ i, |w i * (u i * v i)| := Finset.abs_sum_le_sum_abs _ _
      _ = W * ∑ i, a i * (|u i| * |v i|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_mul]
        simp only [ha]
        field_simp
      _ ≤ W * (weightedNorm w u p * weightedNorm w v q) :=
        mul_le_mul_of_nonneg_left H' hW.le
      _ = W * weightedNorm w u p * weightedNorm w v q := by ring

end OMA.S_arxiv_2004_14497

open OMA.S_arxiv_2004_14497 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497.main := by
  intro Ω _ μ _ c w u v p q h hW ε hε
  obtain ⟨C, hC, hev⟩ := hW ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with n hn
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  by_contra hcon
  push_neg at hcon
  have hk := key (w n ω) (u n ω) (v n ω) p q h
  have h1 := wn_nonneg (w n ω) (u n ω) p
  have h2 := wn_nonneg (w n ω) (v n ω) q
  have h3 := wm_nonneg (w n ω)
  rw [abs_of_nonneg h3] at hcon
  have : |c n * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q|
      = |c n| * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q := by
    rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
  rw [this] at hω
  have h4 : weightMass (w n ω) * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q
      ≤ C * |c n| * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q := by
    gcongr
  linarith [hk, h4, hω]
