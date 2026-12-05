import OMAStatements.S_arxiv_2007_15160
import Mathlib

open Filter Asymptotics

namespace OMA.S_arxiv_2007_15160

private lemma count_bound (a σ : ℝ) (ha : 0 < a) (hσ : 0 < σ) :
    |countFamily a σ - σ / a| ≤ 1 := by
  have hx : 0 < σ / a := div_pos hσ ha
  have hset : {n : ℕ | 0 < n ∧ (n : ℝ) * a < σ} = ((Finset.Ioo 0 ⌈σ / a⌉₊ : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.coe_Ioo, Set.mem_Ioo, Nat.lt_ceil, lt_div_iff₀ ha]
  unfold countFamily
  rw [hset, Set.ncard_coe_finset, Nat.card_Ioo]
  have h1 : 1 ≤ ⌈σ / a⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero]; exact not_le.mpr hx)
  have h2 := Nat.le_ceil (σ / a)
  have h3 := Nat.ceil_lt_add_one hx.le
  have h4 : ((⌈σ / a⌉₊ - 0 - 1 : ℕ) : ℝ) = (⌈σ / a⌉₊ : ℝ) - 1 := by
    rw [Nat.sub_zero, Nat.cast_sub h1]; simp
  rw [h4, abs_le]
  constructor <;> linarith

private lemma sine_pos (q m : ℕ) (hm : m < q / 2) : 0 < cornerSine q m := by
  unfold cornerSine
  have hq : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hlt : (2 * (m : ℝ) + 1) < 2 * (q : ℝ) := by
    have : 2 * m + 1 < 2 * q := by omega
    exact_mod_cast this
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos
    positivity
  · have h2q : (0 : ℝ) < 2 * (q : ℝ) := by positivity
    calc (2 * (m : ℝ) + 1) * (Real.pi / (2 * (q : ℝ)))
        < (2 * (q : ℝ)) * (Real.pi / (2 * (q : ℝ))) :=
          mul_lt_mul_of_pos_right hlt (div_pos Real.pi_pos h2q)
      _ = Real.pi := by field_simp

private lemma fam_bound (q : ℕ) (M σ : ℝ) (hM : 0 < M) (hσ : 0 < σ) :
    |∑ m ∈ Finset.range (q / 2), (countFamily (Real.pi * cornerSine q m / M) σ -
      M * σ / (Real.pi * cornerSine q m))| ≤ ((q / 2 : ℕ) : ℝ) := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have : ∀ m ∈ Finset.range (q / 2), |countFamily (Real.pi * cornerSine q m / M) σ -
      M * σ / (Real.pi * cornerSine q m)| ≤ 1 := by
    intro m hm
    have hs := sine_pos q m (Finset.mem_range.mp hm)
    have ha : 0 < Real.pi * cornerSine q m / M := div_pos (mul_pos Real.pi_pos hs) hM
    have h := count_bound _ σ ha hσ
    have e : σ / (Real.pi * cornerSine q m / M) = M * σ / (Real.pi * cornerSine q m) := by
      field_simp
    rwa [e] at h
  refine le_trans (Finset.sum_le_sum this) ?_
  simp

end OMA.S_arxiv_2007_15160

open OMA.S_arxiv_2007_15160 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr hqr M hM
  apply IsBigO.of_bound (1 + ((q / 2 : ℕ) : ℝ) + ((r / 2 : ℕ) : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  rw [norm_one, mul_one, Real.norm_eq_abs]
  have hA : |(((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - M * σ / Real.pi)| ≤ 1 := by
    have h := count_bound (Real.pi / M) σ (div_pos Real.pi_pos hM) hσ
    have e : σ / (Real.pi / M) = M * σ / Real.pi := by field_simp
    rw [e] at h
    rw [abs_mul]
    have h0 : (0 : ℝ) ≤ (((q * r) % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (((q * r) % 2 : ℕ) : ℝ) ≤ 1 := by
      have : (q * r) % 2 ≤ 1 := by omega
      exact_mod_cast this
    rw [abs_of_nonneg h0]
    calc (((q * r) % 2 : ℕ) : ℝ) * |countFamily (Real.pi / M) σ - M * σ / Real.pi|
        ≤ 1 * 1 := mul_le_mul h1 h (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hB := fam_bound q M σ hM hσ
  have hC := fam_bound r M σ hM hσ
  have e : edgeCount q r M σ -
      ((((q * r) % 2 : ℕ) : ℝ) * (M * σ / Real.pi) +
        (∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m)) +
        ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m))
      = (((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - M * σ / Real.pi)
        + (∑ m ∈ Finset.range (q / 2), (countFamily (Real.pi * cornerSine q m / M) σ -
            M * σ / (Real.pi * cornerSine q m)))
        + ∑ m ∈ Finset.range (r / 2), (countFamily (Real.pi * cornerSine r m / M) σ -
            M * σ / (Real.pi * cornerSine r m)) := by
    unfold edgeCount
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add hA hB)) hC)
