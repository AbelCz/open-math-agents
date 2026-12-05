import OMAStatements.S_mo_373562
import Mathlib

open MeasureTheory OMA.S_mo_373562 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_373562.main := by
  intro δ hδ
  have hlog := @log_riemannZeta_eq (1 + δ) (by linarith)
  refine ⟨?_, hlog.symm⟩
  have hcnn : ∀ n, 0 ≤ coefficient n := fun n =>
    div_nonneg vonMangoldt_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))
  have hc0 : coefficient 0 = 0 := by simp [coefficient]
  have hc1 : coefficient 1 = 0 := by simp [coefficient]
  have hcle : ∀ n, coefficient n ≤ ((n : ℝ))⁻¹ := by
    intro n
    rcases lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [hc0]
      · simp [hc1]
    · have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h)
      have hn : (0 : ℝ) < n := by positivity
      rw [coefficient, div_le_iff₀ (by positivity)]
      calc vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
        _ = (n : ℝ)⁻¹ * (n * Real.log n) := by field_simp
  set F : ℕ → ℝ → ℝ := fun n x =>
    (Set.Ici (n : ℝ)).indicator (fun x => coefficient n * x ^ (-(δ + 1))) x with hF
  have hexp : (-(δ + 1)) < -1 := by linarith
  have hFmeas : ∀ n, Measurable (F n) := by
    intro n
    exact (measurable_const.mul (measurable_id.pow_const _)).indicator measurableSet_Ici
  have hFnn : ∀ n x, 0 ≤ x → 0 ≤ F n x := by
    intro n x hx
    simp only [hF, Set.indicator]
    split_ifs
    · exact mul_nonneg (hcnn n) (Real.rpow_nonneg hx _)
    · exact le_rfl
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    intro n
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hexp one_pos).const_mul (coefficient n))
      (hFmeas n).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
    have hx0 : 0 ≤ x := by simp at hx; linarith
    rw [Real.norm_of_nonneg (hFnn n x hx0)]
    simp only [hF, Set.indicator]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hcnn n) (Real.rpow_nonneg hx0 _)
  set bn : ℕ → ℝ := fun n => coefficient n * (n : ℝ) ^ (-δ) / δ with hbn
  have hI : ∀ n, ∫ x in Set.Ioi (1 : ℝ), F n x = bn n := by
    intro n
    rcases lt_or_ge n 2 with h | h
    · have hz : coefficient n = 0 := by interval_cases n <;> simp [hc0, hc1]
      have : F n = fun _ => 0 := by
        funext x; simp [hF, hz]
      rw [this]; simp [hbn, hz]
    · rw [show F n = (Set.Ici (n : ℝ)).indicator (fun x => coefficient n * x ^ (-(δ + 1))) from rfl,
        setIntegral_indicator measurableSet_Ici]
      have hs : Set.Ioi (1 : ℝ) ∩ Set.Ici (n : ℝ) = Set.Ici (n : ℝ) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
        constructor
        · exact fun h => h.2
        · intro hx
          have : (2 : ℝ) ≤ n := by exact_mod_cast h
          exact ⟨by linarith, hx⟩
      rw [hs, integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_Ioi_rpow_of_lt hexp (by positivity : (0 : ℝ) < n)]
      simp only [hbn]
      have : -(δ + 1) + 1 = -δ := by ring
      rw [this]
      field_simp
  have hnorm : ∀ n, ∫ x in Set.Ioi (1 : ℝ), ‖F n x‖ = bn n := by
    intro n
    rw [← hI n]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := by simp at hx; linarith
    exact Real.norm_of_nonneg (hFnn n x hx0)
  have hbnsum : Summable bn := by
    have hmaj : Summable (fun n : ℕ => (((n : ℝ) ^ (1 + δ))⁻¹) / δ) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith)).div_const δ
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmaj
    · exact div_nonneg (mul_nonneg (hcnn n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hδ.le
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [show bn 0 = 0 by simp [hbn, hc0]]
        exact div_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by simp) _)) hδ.le
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        simp only [hbn]
        apply div_le_div_of_nonneg_right _ hδ.le
        calc coefficient n * (n : ℝ) ^ (-δ) ≤ ((n : ℝ))⁻¹ * (n : ℝ) ^ (-δ) :=
              mul_le_mul_of_nonneg_right (hcle n) (Real.rpow_nonneg hn'.le _)
          _ = (((n : ℝ) ^ (1 + δ))⁻¹) := by
              rw [Real.rpow_add hn', Real.rpow_neg hn'.le, Real.rpow_one]
              field_simp
  have hHas := hasSum_integral_of_summable_integral_norm hFint
    (by simpa only [hnorm] using hbnsum)
  simp only [hI] at hHas
  have hpt : ∀ x : ℝ, 1 < x →
      ∑' n, F n x = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coefficient n) * x ^ (-(δ + 1)) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊ + 1))]
    · have hrange : Finset.range (⌊x⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [Finset.sum_mul, hrange, Finset.sum_insert (by simp), hF]
      simp only [Set.indicator_of_mem, Set.mem_Ici, hc0, zero_mul]
      simp only [Nat.cast_zero, Set.mem_Ici, hx0, Set.indicator_of_mem, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : (k : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp (Finset.mem_Icc.mp hk).2
      simp [Set.indicator_of_mem, Set.mem_Ici, hk']
    · intro k hk
      have : ¬ ((k : ℝ) ≤ x) := by
        intro h
        exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hx0).mpr h)))
      simp [hF, Set.indicator_of_notMem, this]
  have hint : ∫ x in Set.Ioi (1 : ℝ), (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coefficient n) * x ^ (-(δ + 1)) =
      ∑' n, bn n := by
    rw [hHas.tsum_eq]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (hpt x hx).symm
  rw [hint, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [hbn]
  by_cases hΛ : vonMangoldt n = 0
  · simp [coefficient, hΛ]
  · have hn2 : 2 ≤ n := by
      by_contra hlt
      push Not at hlt
      interval_cases n <;> simp at hΛ
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have hn' : (0 : ℝ) < n := by positivity
    rw [coefficient, Real.rpow_add hn', Real.rpow_neg hn'.le, Real.rpow_one]
    field_simp
