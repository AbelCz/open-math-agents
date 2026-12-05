import OMAStatements.S_mo_461305

-- Problem: Monotone Characteristic Function
-- Upstream: formal-conjectures statements/mo-461305.lean:0 (declaration OMA.S_mo_461305.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw hs hv
  have key : ∀ t : ℝ, charFun (OMA.S_mo_461305.mixture w v) t =
      ∑ i, ((w i : ℝ) : ℂ) * Complex.exp (-(((v i : ℝ≥0) : ℝ) * t ^ 2 / 2 : ℝ)) := by
    intro t
    unfold OMA.S_mo_461305.mixture
    rw [charFun_apply, integral_finset_sum_measure]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_smul_measure, ← charFun_apply, charFun_gaussianReal]
      rw [ENNReal.toReal_ofReal (hw i)]
      simp only [Complex.real_smul]
      congr 2
      push_cast
      simp
    · intro i _
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact (Measurable.aestronglyMeasurable (by fun_prop))
      · rw [Complex.norm_exp]; simp
  have hre : ∀ t : ℝ, charFun (OMA.S_mo_461305.mixture w v) t =
      ((∑ i, w i * Real.exp (-(((v i : ℝ≥0) : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) := by
    intro t
    rw [key]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; rfl
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rw [hre]; exact Complex.ofReal_im _
  · intro a ha b hb hab
    simp only [hre, Complex.ofReal_re]
    have hvpos : ∀ i, (0:ℝ) < v i := fun i => by exact_mod_cast hv i
    obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
      by_contra hcon
      push_neg at hcon
      have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
      linarith
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · apply mul_le_mul_of_nonneg_left _ (hw i)
      apply Real.exp_le_exp.2
      have := hvpos i
      have ha' : (0:ℝ) < a := ha
      nlinarith [mul_pos this ha', sq_nonneg (b - a), mul_pos this (by simpa using ha : (0:ℝ) < a)]
    · apply mul_lt_mul_of_pos_left _ hj
      apply Real.exp_lt_exp.2
      have := hvpos j
      have ha' : (0:ℝ) < a := ha
      nlinarith [mul_pos this ha', mul_pos this (sub_pos.2 hab), mul_pos (mul_pos this (sub_pos.2 hab)) (add_pos ha' (lt_trans ha' hab))]
  · have : Tendsto (fun t : ℝ => ∑ i, w i * Real.exp (-(((v i : ℝ≥0) : ℝ) * t ^ 2 / 2))) atTop (𝓝 0) := by
      have h0 : (0:ℝ) = ∑ i : Fin n, w i * 0 := by simp
      rw [h0]
      refine tendsto_finset_sum _ fun i _ => ?_
      refine Tendsto.const_mul _ ?_
      refine Real.tendsto_exp_atBot.comp ?_
      have hvpos : (0:ℝ) < v i := by exact_mod_cast hv i
      have : Tendsto (fun t : ℝ => ((v i : ℝ≥0) : ℝ) * t ^ 2 / 2) atTop atTop := by
        refine Tendsto.atTop_div_const (by norm_num) ?_
        exact Tendsto.const_mul_atTop hvpos (tendsto_pow_atTop (by norm_num))
      exact tendsto_neg_atTop_atBot.comp this
    have h2 : Tendsto (fun t : ℝ => charFun (OMA.S_mo_461305.mixture w v) t) atTop (𝓝 ((0:ℝ):ℂ)) := by
      simp only [hre]; exact (Complex.continuous_ofReal.tendsto 0).comp this
    simpa using h2
