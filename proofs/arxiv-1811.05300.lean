import OMAStatements.S_arxiv_1811_05300
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_1811_05300 in
theorem freq_ge (n : ℕ) : Real.pi / 2 ≤ frequency n := by
  unfold frequency
  have : (1:ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    have : (1:ℕ) ≤ 2 * n + 1 := by omega
    exact_mod_cast this
  nlinarith [Real.pi_pos]

open OMA.S_arxiv_1811_05300 in
theorem sum_bound (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * frequency n ^ 2) / 2 * frequency n) := by
  have hρ : Real.exp (-(a * Real.pi)) < 1 := by
    rw [← Real.exp_zero]; apply Real.exp_lt_exp.mpr; have := Real.pi_pos; nlinarith
  have hρ0 : 0 ≤ Real.exp (-(a * Real.pi)) := (Real.exp_pos _).le
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := Real.exp (-(a * Real.pi)))
    (by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ)
  have h2 := summable_geometric_of_lt_one hρ0 hρ
  have hv : Summable (fun n : ℕ => Real.pi * Real.exp (-(a * Real.pi / 2)) *
      ((n : ℝ) * Real.exp (-(a * Real.pi)) ^ n + Real.exp (-(a * Real.pi)) ^ n)) := by
    refine Summable.mul_left _ (Summable.add ?_ h2)
    simpa using h1
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hv
  · have := freq_ge n; have := Real.pi_pos
    exact mul_nonneg (by positivity) (by linarith)
  · have hf := freq_ge n
    have hf1 : 1 ≤ frequency n := by
      have := Real.pi_gt_three; linarith
    have hfn : frequency n = n * Real.pi + Real.pi / 2 := by
      unfold frequency; push_cast; ring
    have e1 : Real.exp (-a * frequency n ^ 2) ≤ Real.exp (-a * frequency n) := by
      apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg ha.le (mul_nonneg (by linarith : (0:ℝ) ≤ frequency n) (by linarith : (0:ℝ) ≤ frequency n - 1))]
    have e2 : Real.exp (-a * frequency n) =
        Real.exp (-(a * Real.pi)) ^ n * Real.exp (-(a * Real.pi / 2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; rw [hfn]; push_cast; ring
    have hfpos : 0 ≤ frequency n := by linarith [Real.pi_pos]
    calc Real.exp (-a * frequency n ^ 2) / 2 * frequency n
        ≤ Real.exp (-a * frequency n) * frequency n := by
          have := Real.exp_pos (-a * frequency n ^ 2)
          nlinarith
      _ ≤ _ := by
          rw [e2, hfn]
          have := mul_nonneg (mul_nonneg (pow_nonneg hρ0 n) (Real.exp_pos (-(a * Real.pi / 2))).le) Real.pi_pos.le
          nlinarith

open OMA.S_arxiv_1811_05300 in
theorem series_deriv (trig d : ℝ → ℝ) (htr : ∀ x, HasDerivAt trig (d x) x)
    (ht1 : ∀ x, |trig x| ≤ 1) (hd : ∀ x, |d x| ≤ 1) (p : ℕ → ℝ) (hp : ∀ n, |p n| ≤ 1)
    (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z => ∑' n, heatWeight δ t n * trig (frequency n * z) * p n)
      (∑' n, heatWeight δ t n * (frequency n * d (frequency n * x)) * p n) x := by
  have hu := sum_bound (t * δ) (mul_pos ht hδ)
  have hw : ∀ n, 0 ≤ heatWeight δ t n := fun n => by unfold heatWeight; positivity
  have hfn : ∀ n, 0 ≤ frequency n := fun n => by linarith [freq_ge n, Real.pi_pos]
  refine hasDerivAt_tsum (g := fun n z => heatWeight δ t n * trig (frequency n * z) * p n)
    (g' := fun n z => heatWeight δ t n * (frequency n * d (frequency n * z)) * p n)
    (y₀ := 0) (u := fun n => Real.exp (-(t * δ) * frequency n ^ 2) / 2 * frequency n)
    hu (fun n z => ?_) (fun n z => ?_) ?_ x
  · have := ((htr (frequency n * z)).comp z ((hasDerivAt_id z).const_mul (frequency n)))
    have := (this.const_mul (heatWeight δ t n)).mul_const (p n)
    simp only [Function.comp_def, id] at this
    exact this.congr_deriv (by ring)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw n), abs_mul, abs_of_nonneg (hfn n)]
    have hd' := hd (frequency n * z)
    have hp' := hp n
    have hwn := hw n
    have hfnn := hfn n
    have hu' : heatWeight δ t n * frequency n =
        Real.exp (-(t * δ) * frequency n ^ 2) / 2 * frequency n := rfl
    rw [← hu']
    calc heatWeight δ t n * (frequency n * |d (frequency n * z)|) * |p n|
        ≤ heatWeight δ t n * (frequency n * 1) * 1 := by
          apply mul_le_mul _ hp' (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hfnn) hwn
      _ = _ := by ring
  · refine Summable.of_norm_bounded hu (fun n => ?_)
    show ‖heatWeight δ t n * trig (frequency n * 0) * p n‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw n)]
    have h1 := ht1 (frequency n * 0)
    have h2 := hp n
    have h3 : 1 ≤ frequency n := by linarith [freq_ge n, Real.pi_gt_three]
    have h4 := hw n
    unfold heatWeight at *
    calc _ ≤ Real.exp (-(t * δ) * frequency n ^ 2) / 2 * 1 * 1 := by gcongr
      _ ≤ _ := by nlinarith [Real.exp_pos (-(t * δ) * frequency n ^ 2)]

open OMA.S_arxiv_1811_05300 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300.main := by
  intro δ t x y hδ ht _ _
  have hs : ∀ x, |Real.sin x| ≤ 1 := Real.abs_sin_le_one
  have hc : ∀ x, |Real.cos x| ≤ 1 := Real.abs_cos_le_one
  have hnc : ∀ x, |-Real.sin x| ≤ 1 := fun x => by simpa using Real.abs_sin_le_one x
  have hsD : ∀ x, HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin
  have hcD : ∀ x, HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos
  constructor
  · have h1 := (series_deriv Real.sin Real.cos hsD hs hc (fun n => Real.sin (frequency n * y))
      (fun n => hs _) δ t hδ ht x).deriv
    have heq : (fun z => kernel Real.sin δ t z y) =
        fun z => ∑' n, heatWeight δ t n * Real.sin (frequency n * z) * Real.sin (frequency n * y) := rfl
    have heq2 : (fun z => kernel Real.cos δ t x z) =
        fun z => ∑' n, heatWeight δ t n * Real.cos (frequency n * z) * Real.cos (frequency n * x) := by
      ext z; unfold kernel; congr 1; ext n; ring
    have h2 := (series_deriv Real.cos (fun x => -Real.sin x) hcD hc hnc (fun n => Real.cos (frequency n * x))
      (fun n => hc _) δ t hδ ht y).deriv
    rw [heq, h1, heq2, h2, ← tsum_neg]
    congr 1; ext n; ring
  · have h1 := (series_deriv Real.cos (fun x => -Real.sin x) hcD hc hnc (fun n => Real.cos (frequency n * y))
      (fun n => hc _) δ t hδ ht x).deriv
    have heq : (fun z => kernel Real.cos δ t z y) =
        fun z => ∑' n, heatWeight δ t n * Real.cos (frequency n * z) * Real.cos (frequency n * y) := rfl
    have heq2 : (fun z => kernel Real.sin δ t x z) =
        fun z => ∑' n, heatWeight δ t n * Real.sin (frequency n * z) * Real.sin (frequency n * x) := by
      ext z; unfold kernel; congr 1; ext n; ring
    have h2 := (series_deriv Real.sin Real.cos hsD hs hc (fun n => Real.sin (frequency n * x))
      (fun n => hs _) δ t hδ ht y).deriv
    rw [heq, h1, heq2, h2, ← tsum_neg]
    congr 1; ext n; ring
