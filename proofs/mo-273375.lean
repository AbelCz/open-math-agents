import OMAStatements.S_mo_273375
open MeasureTheory in
theorem lemC_273375 (h : ℝ → ℝ) (hc : ContinuousOn h (Set.Ioc 0 1))
    (h0 : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 < h x) (h1 : ∀ x ∈ Set.Ioc (0:ℝ) 1, h x ≤ 1)
    (M : ℝ) (hM : ∀ x ∈ Set.Ioc (0:ℝ) 1, (h x)⁻¹ ≤ M) :
    HasSum (fun k : ℕ => ∑ j ∈ Finset.range (k+1),
      (-1:ℝ)^j * k.choose j * ∫ x in Set.Ioc (0:ℝ) 1, (h x)^j)
      (∫ x in Set.Ioc (0:ℝ) 1, (h x)⁻¹) := by
  have hint : ∀ j : ℕ, Integrable (fun x => (h x)^j) (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    intro j
    refine Integrable.mono' (integrable_const (1:ℝ))
      ((hc.pow j).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h0 x hx).le _)]
    exact pow_le_one₀ (h0 x hx).le (h1 x hx)
  have hI : ∀ j : ℕ, Integrable (fun x => (1 - h x)^j) (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    intro j
    refine Integrable.mono' (integrable_const (1:ℝ))
      (((continuousOn_const.sub hc).pow j).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.2 (h1 x hx)) _)]
    exact pow_le_one₀ (sub_nonneg.2 (h1 x hx)) (by linarith [h0 x hx])
  have hk : ∀ k : ℕ, ∑ j ∈ Finset.range (k+1), (-1:ℝ)^j * k.choose j * ∫ x in Set.Ioc (0:ℝ) 1, (h x)^j
      = ∫ x in Set.Ioc (0:ℝ) 1, (1 - h x)^k := by
    intro k
    have : ∀ x, (1 - h x)^k = ∑ j ∈ Finset.range (k+1), (-1:ℝ)^j * k.choose j * (h x)^j := by
      intro x
      rw [sub_eq_neg_add, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_pow]; simp; ring
    simp_rw [this]
    rw [integral_finsetSum _ (fun j _ => (hint j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  simp_rw [hk]
  have hnn : ∀ k : ℕ, 0 ≤ ∫ x in Set.Ioc (0:ℝ) 1, (1 - h x)^k := fun k =>
    setIntegral_nonneg measurableSet_Ioc (fun x hx => pow_nonneg (sub_nonneg.2 (h1 x hx)) _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, ∫ x in Set.Ioc (0:ℝ) 1, (1 - h x)^i
      = ∫ x in Set.Ioc (0:ℝ) 1, ∑ i ∈ Finset.range N, (1 - h x)^i := by
    intro N
    rw [integral_finsetSum _ (fun i _ => hI i)]
  simp_rw [hsum]
  refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ (integrable_const M) ?_ ?_
  · intro N
    exact (integrable_finsetSum _ (fun i _ => hI i)).aestronglyMeasurable
  · intro N
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hg := hasSum_geometric_of_lt_one (sub_nonneg.2 (h1 x hx)) (by linarith [h0 x hx] : 1 - h x < 1)
    have hle := sum_le_hasSum (Finset.range N) (fun i _ => pow_nonneg (sub_nonneg.2 (h1 x hx)) i) hg
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (sub_nonneg.2 (h1 x hx)) i)]
    have : (1 - (1 - h x))⁻¹ = (h x)⁻¹ := by rw [sub_sub_cancel]
    rw [this] at hle
    exact hle.trans (hM x hx)
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hg := hasSum_geometric_of_lt_one (sub_nonneg.2 (h1 x hx)) (by linarith [h0 x hx] : 1 - h x < 1)
    have := hg.tendsto_sum_nat
    rwa [sub_sub_cancel] at this

noncomputable def uu_273375 (x : ℝ) : ℝ := (Real.pi*x/2)/Real.sin (Real.pi*x/2)

theorem uu_facts (x : ℝ) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    1 ≤ uu_273375 x ∧ uu_273375 x ≤ Real.pi / 2 := by
  obtain ⟨hx0, hx1⟩ := hx
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (Real.pi*x/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  unfold uu_273375
  constructor
  · rw [one_le_div hs]; exact Real.sin_le (by positivity)
  · rw [div_le_iff₀ hs]
    have := Real.mul_le_sin (x := Real.pi*x/2) (by positivity) (by nlinarith)
    have h2 : 2 / Real.pi * (Real.pi * x / 2) = x := by field_simp
    rw [h2] at this
    nlinarith

theorem uu_cont : ContinuousOn uu_273375 (Set.Ioc (0:ℝ) 1) := by
  have hpi := Real.pi_pos
  unfold uu_273375
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  exact (Real.sin_pos_of_pos_of_lt_pi (by have := hx.1; positivity) (by have := hx.2; nlinarith)).ne'

theorem OMA.solution : type_of% @OMA.S_mo_273375.main := by
  intro n
  dsimp only
  have hpi := Real.pi_pos
  have hz1 : ∀ (a : ℝ) (m : ℕ), a ^ (2 * (m:ℤ)) = a ^ (2 * m) := by
    intro a m
    have : (2 * (m:ℤ)) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast]
  have hz2 : ∀ (a : ℝ) (m : ℕ), a ^ (2 * (-(m:ℤ))) = (a ^ (2 * m))⁻¹ := by
    intro a m
    have : (2 * (-(m:ℤ))) = -((2 * m : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_neg, zpow_natCast]
  have hz3 : ∀ (a : ℝ) (m j : ℕ), a ^ (2 * (-(m:ℤ) * (j:ℤ))) = ((a ^ (2 * m))⁻¹) ^ j := by
    intro a m j
    have : (2 * (-(m:ℤ) * (j:ℤ))) = -((2 * m * j : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_neg, zpow_natCast, pow_mul, inv_pow]
  have hz4 : ∀ (a : ℝ) (m j : ℕ), a ^ (2 * ((m:ℤ) * (j:ℤ))) = (a ^ (2 * m)) ^ j := by
    intro a m j
    have : (2 * ((m:ℤ) * (j:ℤ))) = ((2 * m * j : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast, pow_mul]
  have hf : ∀ g : ℝ → ℝ, ∀ z : ℤ, (∫ x in (0:ℝ)..1, g x) = ∫ x in Set.Ioc (0:ℝ) 1, g x := by
    intro g z; exact intervalIntegral.integral_of_le zero_le_one
  have hMeas := measurableSet_Ioc (a := (0:ℝ)) (b := 1)
  constructor
  · -- part 1
    set h1 : ℝ → ℝ := fun x => ((uu_273375 x) ^ (2 * n))⁻¹ with hh1
    have key := lemC_273375 h1 (by
        refine ContinuousOn.inv₀ (uu_cont.pow _) ?_
        intro x hx; exact pow_ne_zero _ (by linarith [(uu_facts x hx).1]))
      (fun x hx => inv_pos.2 (pow_pos (by linarith [(uu_facts x hx).1]) _))
      (fun x hx => inv_le_one_of_one_le₀ (one_le_pow₀ (uu_facts x hx).1))
      ((Real.pi/2)^(2*n)) (fun x hx => by
        simp only [hh1, inv_inv]
        exact pow_le_pow_left₀ (by linarith [(uu_facts x hx).1]) (uu_facts x hx).2 _)
    have hfn : ∀ j : ℕ, OMA.S_mo_273375.f (-(n:ℤ) * j) = ∫ x in Set.Ioc (0:ℝ) 1, (h1 x)^j := by
      intro j
      unfold OMA.S_mo_273375.f
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.setIntegral_congr_fun hMeas (fun x hx => ?_)
      show uu_273375 x ^ (2 * (-(n:ℤ) * (j:ℤ))) = _
      rw [hz3]
    have hf0 : OMA.S_mo_273375.f (n:ℤ) = ∫ x in Set.Ioc (0:ℝ) 1, (h1 x)⁻¹ := by
      unfold OMA.S_mo_273375.f
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.setIntegral_congr_fun hMeas (fun x hx => ?_)
      show uu_273375 x ^ (2 * (n:ℤ)) = _
      rw [hz1, hh1]; simp only [inv_inv]
    have e1 : (fun k : ℕ => ∑ j ∈ Finset.range (k+1),
        (-1:ℝ)^j * k.choose j * OMA.S_mo_273375.f (-(n:ℤ) * j)) =
        fun k : ℕ => ∑ j ∈ Finset.range (k+1),
        (-1:ℝ)^j * k.choose j * ∫ x in Set.Ioc (0:ℝ) 1, (h1 x)^j := by
      funext k
      exact Finset.sum_congr rfl fun j _ => by rw [hfn j]
    rw [e1, hf0]
    exact key
  · -- part 2
    have hw : (0:ℝ) < (2/Real.pi)^(2*n) := by positivity
    set h2 : ℝ → ℝ := fun x => ((2/Real.pi) * uu_273375 x) ^ (2 * n) with hh2
    have hub : ∀ x ∈ Set.Ioc (0:ℝ) 1, 2/Real.pi ≤ (2/Real.pi) * uu_273375 x ∧
        (2/Real.pi) * uu_273375 x ≤ 1 := by
      intro x hx
      obtain ⟨a1, a2⟩ := uu_facts x hx
      constructor
      · have : (0:ℝ) < 2/Real.pi := by positivity
        nlinarith
      · have : (2/Real.pi) * (Real.pi/2) = 1 := by field_simp
        have h3 : (0:ℝ) < 2/Real.pi := by positivity
        nlinarith
    have key := lemC_273375 h2 (by
        exact (continuousOn_const.mul uu_cont).pow _)
      (fun x hx => pow_pos (by have := (hub x hx).1; have : (0:ℝ) < 2/Real.pi := by positivity
                               linarith) _)
      (fun x hx => pow_le_one₀ (by have : (0:ℝ) < 2/Real.pi := by positivity
                                   nlinarith [(uu_facts x hx).1]) (hub x hx).2)
      (((2/Real.pi)^(2*n))⁻¹) (fun x hx => by
        simp only [hh2]
        refine inv_anti₀ hw ?_
        exact pow_le_pow_left₀ (by positivity) (hub x hx).1 _)
    have hfn : ∀ j : ℕ, ((2/Real.pi)^(2*n))^j * OMA.S_mo_273375.f ((n:ℤ) * j) =
        ∫ x in Set.Ioc (0:ℝ) 1, (h2 x)^j := by
      intro j
      unfold OMA.S_mo_273375.f
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun hMeas (fun x hx => ?_)
      show _ * uu_273375 x ^ (2 * ((n:ℤ) * (j:ℤ))) = _
      rw [hz4, hh2]
      simp only [mul_pow]
    have hf0 : (2/Real.pi)^(2*n) * ∫ x in Set.Ioc (0:ℝ) 1, (h2 x)⁻¹ = OMA.S_mo_273375.f (-(n:ℤ)) := by
      unfold OMA.S_mo_273375.f
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun hMeas (fun x hx => ?_)
      show _ = uu_273375 x ^ (2 * (-(n:ℤ)))
      have hu1 : uu_273375 x ≠ 0 := by linarith [(uu_facts x hx).1]
      rw [hz2, hh2]
      simp only [mul_pow, mul_inv]
      field_simp
    have e1 : (fun k : ℕ => (2/Real.pi)^(2*n) * ∑ j ∈ Finset.range (k+1),
        (-1:ℝ)^j * k.choose j * ((2/Real.pi)^(2*n))^j * OMA.S_mo_273375.f ((n:ℤ) * j)) =
        fun k : ℕ => (2/Real.pi)^(2*n) * ∑ j ∈ Finset.range (k+1),
        (-1:ℝ)^j * k.choose j * ∫ x in Set.Ioc (0:ℝ) 1, (h2 x)^j := by
      funext k
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [← hfn j]; ring
    rw [e1, ← hf0]
    exact key.mul_left _
