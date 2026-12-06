import OMAStatements.S_mo_407247

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_407247.main := by
  rintro ⟨v, hv, -, h2⟩
  have key : ∀ n, (2 : ENNReal) ≤ eLpNorm (fun x => - iteratedDeriv 2 (v n) x - 2) 2
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro n
    obtain ⟨hs, hc, ht⟩ := hv n
    have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (v n) := hs
    have e : iteratedDeriv 2 (v n) = deriv (deriv (v n)) := by simp [iteratedDeriv_succ]
    have hd : Differentiable ℝ (deriv (v n)) := by
      have := hsm.differentiable_iteratedDeriv 1 (by exact_mod_cast (show (1:ℕ∞) < ⊤ by simp))
      simpa [iteratedDeriv_succ] using this
    have hz : ∀ x, x ∉ Set.Ioo (0:ℝ) 1 → deriv (v n) x = 0 := by
      intro x hx
      apply image_eq_zero_of_notMem_tsupport
      intro hx'
      exact hx (ht (tsupport_deriv_subset hx'))
    have hcont : Continuous (iteratedDeriv 2 (v n)) := hsm.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.2 (show (2:ℕ∞) ≤ (⊤:ℕ∞) from le_top))
    have hI : ∫ x in Set.Ioo (0:ℝ) 1, iteratedDeriv 2 (v n) x = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := deriv (v n))]
      · rw [hz 0 (by simp), hz 1 (by simp)]; simp
      · intro x _
        exact (hd x).hasDerivAt
      · rw [← e]; exact hcont.intervalIntegrable _ _
    have hint : IntegrableOn (iteratedDeriv 2 (v n)) (Set.Ioo (0:ℝ) 1) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hJ : ∫ x in Set.Ioo (0:ℝ) 1, (- iteratedDeriv 2 (v n) x - 2) = -2 := by
      have := integral_sub (μ := volume.restrict (Set.Ioo (0:ℝ) 1))
        (f := fun x => - iteratedDeriv 2 (v n) x) (g := fun _ => (2:ℝ)) hint.neg
        (integrableOn_const (by simp) (by simp))
      rw [this, integral_neg, hI]
      simp
    have h1 : ‖∫ x in Set.Ioo (0:ℝ) 1, (- iteratedDeriv 2 (v n) x - 2)‖ₑ ≤
        eLpNorm (fun x => - iteratedDeriv 2 (v n) x - 2) 1 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      rw [eLpNorm_one_eq_lintegral_enorm]
      exact enorm_integral_le_lintegral_enorm _
    have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (f := fun x => - iteratedDeriv 2 (v n) x - 2) (p := 1) (q := 2) (by norm_num)
      (by exact (hcont.neg.sub continuous_const).aestronglyMeasurable)
    rw [hJ] at h1
    have hm : (volume.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ = 1 := by simp
    rw [hm] at h3
    simp only [ENNReal.one_rpow, mul_one] at h3
    refine le_trans ?_ (h1.trans h3)
    rw [enorm_neg]
    refine le_of_eq ?_
    rw [Real.enorm_eq_ofReal (by norm_num)]
    simp
  have := h2.eventually (gt_mem_nhds (show (0:ENNReal) < 2 by norm_num))
  obtain ⟨n, hn⟩ := this.exists
  exact absurd (key n) (not_le.2 hn)
