import OMAStatements.S_mo_261373

-- Problem: Convex support of an exponential family and its mean parameter space $\mathcal{M}$
-- Upstream: formal-conjectures statements/mo-261373.lean:0 (declaration OMA.S_mo_261373.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open OMA.S_mo_261373 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_261373.main := by
  intro d ν hσ
  have hK1 : meanSpace ν ⊆ convexSupport ν := by
    rintro m ⟨P, hP, hac, hint, rfl⟩
    have hae : ∀ᵐ x ∂P, x ∈ ν.support := hac.ae_le Measure.support_mem_ae
    refine Convex.integral_mem (f := id) (convex_convexHull ℝ _).closure isClosed_closure ?_ hint
    filter_upwards [hae] with x hx
    exact subset_closure (subset_convexHull ℝ _ hx)
  have hconv : Convex ℝ (meanSpace ν) := by
    rintro m1 ⟨P1, hP1, hac1, hi1, rfl⟩ m2 ⟨P2, hP2, hac2, hi2, rfl⟩ a b ha hb hab
    refine ⟨ENNReal.ofReal a • P1 + ENNReal.ofReal b • P2, ?_, ?_, ?_, ?_⟩
    · constructor
      simp [Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add ha hb, hab]
    · intro s hs
      simp [Measure.add_apply, Measure.smul_apply, hac1 hs, hac2 hs]
    · exact (hi1.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hi2.smul_measure ENNReal.ofReal_ne_top)
    · have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x) (ENNReal.ofReal a • P1) :=
        hi1.smul_measure ENNReal.ofReal_ne_top
      have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x) (ENNReal.ofReal b • P2) :=
        hi2.smul_measure ENNReal.ofReal_ne_top
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  have hsupp : ν.support ⊆ closure (meanSpace ν) := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hpos : 0 < ν (Metric.ball x (ε / 2)) :=
      (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds _ (by linarith))
    obtain ⟨n, hn⟩ : ∃ n, 0 < ν (Metric.ball x (ε / 2) ∩ spanningSets ν n) := by
      by_contra hcon
      push_neg at hcon
      have : ν (Metric.ball x (ε / 2)) = 0 := by
        have h1 : Metric.ball x (ε / 2) ⊆ ⋃ n, Metric.ball x (ε / 2) ∩ spanningSets ν n := by
          intro y hy
          have : y ∈ ⋃ n, spanningSets ν n := by rw [iUnion_spanningSets]; trivial
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp this
          exact Set.mem_iUnion.mpr ⟨n, hy, hn⟩
        refine measure_mono_null h1 (measure_iUnion_null fun n => ?_)
        exact le_antisymm (hcon n) bot_le
      exact hpos.ne' this
    set A := Metric.ball x (ε / 2) ∩ spanningSets ν n with hA
    have hAm : MeasurableSet A := Metric.isOpen_ball.measurableSet.inter (measurableSet_spanningSets ν n)
    have hAfin : ν A ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_spanningSets_lt_top ν n).ne (measure_mono Set.inter_subset_right)
    have hAx : ∀ y ∈ A, ‖y - x‖ ≤ ε / 2 := by
      intro y hy
      have := hy.1
      rw [Metric.mem_ball, dist_eq_norm] at this
      exact this.le
    let P : Measure (EuclideanSpace ℝ (Fin d)) := (ν A)⁻¹ • ν.restrict A
    have hPprob : IsProbabilityMeasure P := by
      constructor
      simp only [P, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        smul_eq_mul]
      exact ENNReal.inv_mul_cancel hn.ne' hAfin
    have hPac : P ≪ ν := by
      intro s hs
      have h0 : ν.restrict A s = 0 := Measure.restrict_le_self.absolutelyContinuous hs
      simp [P, Measure.smul_apply, h0]
    have hrint : Integrable (id : EuclideanSpace ℝ (Fin d) → _) (ν.restrict A) := by
      refine Measure.integrableOn_of_bounded (M := ‖x‖ + ε / 2) hAfin aestronglyMeasurable_id ?_
      refine (ae_restrict_iff' hAm).mpr (Filter.Eventually.of_forall fun y hy => ?_)
      have := hAx y hy
      simp only [id]
      calc ‖y‖ = ‖(y - x) + x‖ := by simp
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ε / 2 + ‖x‖ := by linarith
        _ = ‖x‖ + ε / 2 := by ring
    have hPint : Integrable (id : EuclideanSpace ℝ (Fin d) → _) P :=
      hrint.smul_measure (ENNReal.inv_ne_top.mpr hn.ne')
    refine ⟨∫ y, y ∂P, ⟨P, hPprob, hPac, hPint, rfl⟩, ?_⟩
    have hb : ‖∫ y, (y - x) ∂P‖ ≤ ε / 2 := by
      have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun y => y - x) (C := ε / 2) ?_
      · simpa using h
      · have : ∀ᵐ y ∂(ν.restrict A), ‖y - x‖ ≤ ε / 2 :=
          (ae_restrict_iff' hAm).mpr (Filter.Eventually.of_forall hAx)
        exact Measure.ae_smul_measure this _
    have heq : ∫ y, (y - x) ∂P = (∫ y, y ∂P) - x := by
      have hPint' : Integrable (fun y : EuclideanSpace ℝ (Fin d) => y) P := hPint
      rw [integral_sub hPint' (integrable_const x)]
      simp
    rw [heq] at hb
    rw [dist_comm, dist_eq_norm]
    linarith
  have hK2 : convexSupport ν ⊆ closure (meanSpace ν) := by
    refine closure_minimal ?_ isClosed_closure
    exact convexHull_min hsupp hconv.closure
  refine ⟨hK1, hK2, ?_⟩
  have hcl : closure (meanSpace ν) = convexSupport ν :=
    subset_antisymm (closure_minimal hK1 isClosed_closure) hK2
  intro x hx
  have hx' : x ∈ interior (closure (meanSpace ν)) := by rw [hcl]; exact hx
  have hspan : affineSpan ℝ (closure (meanSpace ν)) = ⊤ :=
    (hconv.closure.interior_nonempty_iff_affineSpan_eq_top).mp ⟨x, hx'⟩
  have hspan2 : affineSpan ℝ (meanSpace ν) = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine affineSpan_le.mpr ?_
    exact closure_minimal (subset_affineSpan ℝ _) (AffineSubspace.closed_of_finiteDimensional _)
  have hne : (interior (meanSpace ν)).Nonempty := hconv.interior_nonempty_iff_affineSpan_eq_top.mpr hspan2
  rw [hconv.interior_closure_eq_interior_of_nonempty_interior hne] at hx'
  exact interior_subset hx'
