import OMAStatements.S_arxiv_2010_02981

-- Problem: The periodic Lieb-Thirring inequality
-- Upstream: formal-conjectures statements/arxiv-2010.02981.lean:0 (declaration OMA.S_arxiv_2010_02981.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open MeasureTheory Set Real in
lemma son63_beta (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioo (0:ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h1 := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa using ha) (by simpa using hb)
  have h2 : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ x in (0:ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hx
    push_cast
    rw [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (by linarith [hx.2])]
    push_cast
    rfl
  rw [h2] at h1
  have h3 : ((∫ x in (0:ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) =
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
    rw [h1]; push_cast; rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  have h4 := Complex.ofReal_injective h3
  rw [← h4, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

open MeasureTheory Set Real in
lemma son63_rad (d : ℕ) (hd : 0 < d) (γ : ℝ) (hγ : 0 ≤ γ) :
    ∫ y in Ioi (0:ℝ), y ^ (d - 1) • (if y ^ 2 < 1 then (1 - y ^ 2) ^ γ else 0) =
      (1 / 2) * (Real.Gamma ((d:ℝ) / 2) * Real.Gamma (γ + 1) / Real.Gamma ((d:ℝ) / 2 + (γ + 1))) := by
  set G : ℝ → ℝ := fun u => if u < 1 then (1 - u) ^ γ else 0 with hG
  set g : ℝ → ℝ := fun u => (u ^ ((d:ℝ) / 2 - 1) / 2) * G u with hg
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) (p := 2) (by norm_num)
  have hpt : ∀ x ∈ Ioi (0:ℝ), x ^ (d - 1) • (if x ^ 2 < 1 then (1 - x ^ 2) ^ γ else 0) =
      ((2:ℝ) * x ^ ((2:ℝ) - 1)) • g (x ^ (2:ℝ)) := by
    intro x hx
    have hx0 : 0 < x := hx
    simp only [hg, hG, smul_eq_mul, Real.rpow_two]
    have e1 : (x ^ 2) ^ ((d:ℝ) / 2 - 1) = x ^ ((d:ℝ) - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1; push_cast; ring
    have e2 : x ^ ((2:ℝ) - 1) * x ^ ((d:ℝ) - 2) = x ^ (d - 1) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub hd]; push_cast; ring
    rw [e1]
    have : (2:ℝ) * x ^ ((2:ℝ) - 1) * (x ^ ((d:ℝ) - 2) / 2 * (if x ^ 2 < 1 then (1 - x ^ 2) ^ γ else 0)) =
        (x ^ ((2:ℝ) - 1) * x ^ ((d:ℝ) - 2)) * (if x ^ 2 < 1 then (1 - x ^ 2) ^ γ else 0) := by ring
    rw [this, e2]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, hsub]
  have hint : ∫ y in Ioi (0:ℝ), g y = (1/2) * ∫ x in Ioo (0:ℝ) 1, x ^ ((d:ℝ)/2 - 1) * (1 - x) ^ ((γ + 1) - 1) := by
    have hind : ∀ y ∈ Ioi (0:ℝ), g y = (Ioo (0:ℝ) 1).indicator
        (fun x => (1/2) * (x ^ ((d:ℝ)/2 - 1) * (1 - x) ^ ((γ + 1) - 1))) y := by
      intro y hy
      have hy0 : 0 < y := hy
      simp only [hg, hG, Set.indicator, Set.mem_Ioo]
      by_cases h : y < 1
      · rw [if_pos h, if_pos ⟨hy0, h⟩]; simp only [add_sub_cancel_right]; ring
      · rw [if_neg h, if_neg (fun h' => h h'.2)]; simp
    rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioo,
      Set.Ioi_inter_Ioo, integral_const_mul, max_self]
  rw [hint, son63_beta ((d:ℝ)/2) (γ+1) (by positivity) (by linarith)]


open MeasureTheory Set Real OMA.S_arxiv_2010_02981 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main := by
  intro d γ hd hγ _ _
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun y => negativeMoment γ (y ^ 2))
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      Real.sqrt Real.pi ^ d / Real.Gamma ((d:ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    rw [ENNReal.toReal_ofReal]
    positivity
  have hrad := son63_rad d hd γ hγ
  simp only [negativeMoment] at h1 ⊢
  rw [h1, finrank_euclideanSpace_fin, hvol]
  simp only [nsmul_eq_mul, smul_eq_mul] at hrad ⊢
  rw [hrad]
  have hg : Real.Gamma ((d:ℝ) / 2 + 1) = ((d:ℝ) / 2) * Real.Gamma ((d:ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hsq : Real.sqrt Real.pi ^ d = Real.pi ^ ((d:ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hpi : Real.pi ^ d = Real.pi ^ ((d:ℝ) / 2) * Real.pi ^ ((d:ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast]
    congr 1; ring
  have hG0 : 0 < Real.Gamma ((d:ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG1 : 0 < Real.Gamma (γ + (d:ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpp : 0 < Real.pi ^ ((d:ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have e : (d:ℝ) / 2 + (γ + 1) = γ + (d:ℝ) / 2 + 1 := by ring
  rw [hsq, hg, e, mul_pow, hpi]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  field_simp
