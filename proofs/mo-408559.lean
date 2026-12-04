import OMAStatements.S_mo_408559
import Mathlib

open scoped ContDiff Manifold
open OMA.S_mo_408559

theorem OMA.d1 (F : ℝ × ℝ → ℝ) (hF : Differentiable ℝ F) (t x : ℝ) :
    deriv (fun s => F (s, x)) t = fderiv ℝ F (t, x) (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hF (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv

theorem OMA.d2 (F : ℝ × ℝ → ℝ) (hF : Differentiable ℝ F) (t x : ℝ) :
    deriv (fun z => F (t, z)) x = fderiv ℝ F (t, x) (0, 1) := by
  have h1 : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hF (t, x)).hasFDerivAt.comp_hasDerivAt x h1).deriv

theorem OMA.fderiv_ne (p : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => Real.sin p.1 * Real.exp p.2) p ≠ 0 := by
  intro h0
  have hdiff : Differentiable ℝ (fun p : ℝ × ℝ => Real.sin p.1 * Real.exp p.2) := by fun_prop
  have e1 := OMA.d1 _ hdiff p.1 p.2
  have e2 := OMA.d2 _ hdiff p.1 p.2
  rw [show (p.1, p.2) = p from rfl, h0] at e1 e2
  have g1 : HasDerivAt (fun s => Real.sin s * Real.exp p.2) (Real.cos p.1 * Real.exp p.2) p.1 :=
    (Real.hasDerivAt_sin p.1).mul_const _
  have g2 : HasDerivAt (fun z => Real.sin p.1 * Real.exp z) (Real.sin p.1 * Real.exp p.2) p.2 :=
    (Real.hasDerivAt_exp p.2).const_mul _
  rw [g1.deriv] at e1
  rw [g2.deriv] at e2
  simp only [zero_apply] at e1 e2
  have hc : Real.cos p.1 = 0 := by
    rcases mul_eq_zero.1 e1 with h | h
    · exact h
    · exact absurd h (Real.exp_pos _).ne'
  have hs : Real.sin p.1 = 0 := by
    rcases mul_eq_zero.1 e2 with h | h
    · exact h
    · exact absurd h (Real.exp_pos _).ne'
  have := Real.sin_sq_add_cos_sq p.1
  rw [hc, hs] at this
  norm_num at this

theorem OMA.notBundle (f : ℝ × ℝ → ℝ) (hf : ∀ p, f p = Real.sin p.1 * Real.exp p.2)
    (F : Type) [TopologicalSpace F] (e : Bundle.Trivialization F f) (h0 : (0 : ℝ) ∈ e.baseSet) :
    False := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_baseSet 0 h0
  have hc : Real.exp (Real.log (ε / 2)) = ε / 2 := Real.exp_log (by positivity)
  have hW : IsPreconnected (f ⁻¹' Metric.ball 0 ε) := by
    apply isPreconnected_of_forall ((0 : ℝ), Real.log (ε / 2))
    intro p hp
    have hp' : |Real.sin p.1 * Real.exp p.2| < ε := by
      have : f p ∈ Metric.ball (0 : ℝ) ε := hp
      rw [mem_ball_zero_iff, Real.norm_eq_abs, hf] at this
      exact this
    refine ⟨(fun t : ℝ => (p.1, t)) '' Set.uIcc p.2 (Real.log (ε / 2)) ∪
      Set.range (fun x : ℝ => (x, Real.log (ε / 2))), ?_, ?_, ?_, ?_⟩
    · rintro q (⟨t, ht, rfl⟩ | ⟨x, rfl⟩)
      · show f (p.1, t) ∈ Metric.ball (0 : ℝ) ε
        rw [mem_ball_zero_iff, Real.norm_eq_abs, hf, abs_mul, abs_of_pos (Real.exp_pos _)]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hp'
        rcases Set.mem_uIcc.1 ht with h | h
        · have h1 : Real.exp t ≤ Real.exp (Real.log (ε / 2)) := Real.exp_le_exp.2 h.2
          have h2 := Real.abs_sin_le_one p.1
          have h3 := Real.exp_pos t
          calc |Real.sin p.1| * Real.exp t ≤ 1 * Real.exp (Real.log (ε / 2)) :=
                mul_le_mul h2 h1 h3.le zero_le_one
            _ < ε := by rw [hc]; linarith
        · have h1 : Real.exp t ≤ Real.exp p.2 := Real.exp_le_exp.2 h.2
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hp'
      · show f (x, Real.log (ε / 2)) ∈ Metric.ball (0 : ℝ) ε
        rw [mem_ball_zero_iff, Real.norm_eq_abs, hf, abs_mul, abs_of_pos (Real.exp_pos _), hc]
        have h2 := Real.abs_sin_le_one x
        nlinarith
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl ⟨p.2, Set.left_mem_uIcc, rfl⟩
    · exact IsPreconnected.union (p.1, Real.log (ε / 2)) ⟨_, Set.right_mem_uIcc, rfl⟩ ⟨p.1, rfl⟩
        (isPreconnected_uIcc.image _ (by fun_prop : Continuous fun t : ℝ => (p.1, t)).continuousOn)
        (isPreconnected_range (by fun_prop))
  have hsrc : f ⁻¹' Metric.ball 0 ε ⊆ e.source := fun p hp => e.mem_source.2 (hball hp)
  have hgW : IsPreconnected ((fun p => (e p).2) '' (f ⁻¹' Metric.ball 0 ε)) :=
    hW.image _ ((continuous_snd.comp_continuousOn e.toOpenPartialHomeomorph.continuousOn).mono hsrc)
  have huniv : (fun p => (e p).2) '' (f ⁻¹' Metric.ball 0 ε) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    have ht : ((0 : ℝ), y) ∈ e.target := e.mem_target.2 h0
    refine ⟨e.toOpenPartialHomeomorph.symm (0, y), ?_, ?_⟩
    · show f (e.toOpenPartialHomeomorph.symm (0, y)) ∈ Metric.ball (0 : ℝ) ε
      rw [e.proj_symm_apply ht]
      exact Metric.mem_ball_self hε
    · show (e (e.toOpenPartialHomeomorph.symm (0, y))).2 = y
      rw [e.apply_symm_apply ht]
  rw [huniv] at hgW
  have hσ : Continuous (fun y : F => e.toOpenPartialHomeomorph.symm ((0 : ℝ), y)) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop)
      (fun y => e.mem_target.2 h0)
  have hS : IsPreconnected ((fun p : ℝ × ℝ => p.1) ''
      ((fun y : F => e.toOpenPartialHomeomorph.symm ((0 : ℝ), y)) '' Set.univ)) :=
    (hgW.image _ hσ.continuousOn).image _ continuous_fst.continuousOn
  have hz : ∀ p : ℝ × ℝ, f p = 0 →
      p ∈ (fun y : F => e.toOpenPartialHomeomorph.symm ((0 : ℝ), y)) '' Set.univ := by
    intro p hp
    have hps : p ∈ e.source := e.mem_source.2 (by rw [hp]; exact h0)
    refine ⟨(e p).2, Set.mem_univ _, ?_⟩
    have h1 : ((0 : ℝ), (e p).2) = e p := by
      apply Prod.ext
      · show (0 : ℝ) = (e p).1
        rw [e.coe_fst hps, hp]
      · rfl
    show e.toOpenPartialHomeomorph.symm ((0 : ℝ), (e p).2) = p
    rw [h1]
    exact e.toOpenPartialHomeomorph.left_inv hps
  have m0 : (0 : ℝ) ∈ (fun p : ℝ × ℝ => p.1) ''
      ((fun y : F => e.toOpenPartialHomeomorph.symm ((0 : ℝ), y)) '' Set.univ) :=
    ⟨(0, 0), hz (0, 0) (by rw [hf]; simp), rfl⟩
  have mπ : Real.pi ∈ (fun p : ℝ × ℝ => p.1) ''
      ((fun y : F => e.toOpenPartialHomeomorph.symm ((0 : ℝ), y)) '' Set.univ) :=
    ⟨(Real.pi, 0), hz _ (by rw [hf]; simp), rfl⟩
  have hmid := hS.Icc_subset m0 mπ
    (show Real.pi / 2 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
  obtain ⟨p, ⟨y, -, rfl⟩, hp1⟩ := hmid
  have hfp : f (e.toOpenPartialHomeomorph.symm ((0 : ℝ), y)) = 0 :=
    e.proj_symm_apply (e.mem_target.2 h0)
  rw [hf] at hfp
  simp only at hp1
  rw [hp1, Real.sin_pi_div_two, one_mul] at hfp
  exact (Real.exp_pos _).ne' hfp

abbrev OMA.Z (a : ℝ) : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => Real.sin p.1 * Real.exp p.2) ⁻¹' {a}

theorem OMA.Rsymm (A B : Set (ℝ × ℝ)) (h : AreDiffeomorphic (E := ℝ × ℝ) (M := ℝ × ℝ) A B) :
    AreDiffeomorphic (E := ℝ × ℝ) (M := ℝ × ℝ) B A := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨ψ, φ, h2, h1, h4, h3, h6, h5⟩

theorem OMA.Rtrans (A B C : Set (ℝ × ℝ)) (h : AreDiffeomorphic (E := ℝ × ℝ) (M := ℝ × ℝ) A B)
    (h' : AreDiffeomorphic (E := ℝ × ℝ) (M := ℝ × ℝ) B C) :
    AreDiffeomorphic (E := ℝ × ℝ) (M := ℝ × ℝ) A C := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨φ', ψ', k1, k2, k3, k4, k5, k6⟩ := h'
  exact ⟨φ' ∘ φ, ψ ∘ ψ', k1.comp h1, h2.comp k2, h3.comp k3 h1, k4.comp h4 k2,
    k5.comp h5 h1, h6.comp k6 k2⟩

theorem OMA.Rtranslate (a r : ℝ) :
    AreDiffeomorphic (E := ℝ × ℝ) (M := ℝ × ℝ) (OMA.Z a) (OMA.Z (a * Real.exp r)) := by
  refine ⟨fun p => (p.1, p.2 + r), fun p => (p.1, p.2 - r), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p (hp : Real.sin p.1 * Real.exp p.2 = a)
    show Real.sin p.1 * Real.exp (p.2 + r) = a * Real.exp r
    rw [Real.exp_add, ← mul_assoc, hp]
  · intro p (hp : Real.sin p.1 * Real.exp p.2 = a * Real.exp r)
    show Real.sin p.1 * Real.exp (p.2 - r) = a
    rw [Real.exp_sub, ← mul_div_assoc, hp, mul_div_assoc, div_self (Real.exp_pos r).ne', mul_one]
  · intro p _
    apply Prod.ext <;> simp
  · intro p _
    apply Prod.ext <;> simp
  · exact (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2 + r)).contMDiff.contMDiffOn
  · exact (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2 - r)).contMDiff.contMDiffOn

theorem OMA.Rshift (a : ℝ) :
    AreDiffeomorphic (E := ℝ × ℝ) (M := ℝ × ℝ) (OMA.Z a) (OMA.Z (-a)) := by
  refine ⟨fun p => (p.1 + Real.pi, p.2), fun p => (p.1 - Real.pi, p.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p (hp : Real.sin p.1 * Real.exp p.2 = a)
    show Real.sin (p.1 + Real.pi) * Real.exp p.2 = -a
    rw [Real.sin_add_pi, neg_mul, hp]
  · intro p (hp : Real.sin p.1 * Real.exp p.2 = -a)
    show Real.sin (p.1 - Real.pi) * Real.exp p.2 = a
    rw [Real.sin_sub_pi, neg_mul, hp, neg_neg]
  · intro p _
    apply Prod.ext <;> simp
  · intro p _
    apply Prod.ext <;> simp
  · exact (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 + Real.pi, p.2)).contMDiff.contMDiffOn
  · exact (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 - Real.pi, p.2)).contMDiff.contMDiffOn

theorem OMA.key (x : ℝ) (hx : 0 < Real.sin x) :
    ∃ k : ℤ, Real.arctan (-Real.cos x / Real.sin x) = x - Real.pi / 2 - k * (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨⌊x / (2 * Real.pi)⌋, ?_⟩
  have hsin : Real.sin (x - ⌊x / (2 * Real.pi)⌋ * (2 * Real.pi)) = Real.sin x :=
    Real.sin_sub_int_mul_two_pi x _
  have hcos : Real.cos (x - ⌊x / (2 * Real.pi)⌋ * (2 * Real.pi)) = Real.cos x :=
    Real.cos_sub_int_mul_two_pi x _
  have hθ0 : 0 ≤ x - ⌊x / (2 * Real.pi)⌋ * (2 * Real.pi) := by
    have := Int.floor_le (x / (2 * Real.pi))
    have := (le_div_iff₀ h2pi).1 this
    linarith
  have hθ1 : x - ⌊x / (2 * Real.pi)⌋ * (2 * Real.pi) < 2 * Real.pi := by
    have := Int.lt_floor_add_one (x / (2 * Real.pi))
    have := (div_lt_iff₀ h2pi).1 this
    linarith
  have hθpos : 0 < x - ⌊x / (2 * Real.pi)⌋ * (2 * Real.pi) := by
    rcases hθ0.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.sin_zero] at hsin
      linarith
  have hθpi : x - ⌊x / (2 * Real.pi)⌋ * (2 * Real.pi) < Real.pi := by
    by_contra hcon
    push Not at hcon
    have h1 := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (x := x - ⌊x / (2 * Real.pi)⌋ * (2 * Real.pi) - 2 * Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi, hsin] at h1
    linarith
  have hat := Real.arctan_tan (x := x - ⌊x / (2 * Real.pi)⌋ * (2 * Real.pi) - Real.pi / 2)
    (by linarith) (by linarith)
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, hsin, hcos] at hat
  rw [hat]
  ring

theorem OMA.Rzero : AreDiffeomorphic (E := ℝ × ℝ) (M := ℝ × ℝ) (OMA.Z 0) (OMA.Z 1) := by
  refine ⟨fun p => (2 * p.1 + Real.pi / 2 + Real.arctan p.2, -Real.log (Real.cos (Real.arctan p.2))),
    fun p => ((p.1 - Real.pi / 2 - Real.arctan (-Real.cos p.1 / Real.sin p.1)) / 2,
      -Real.cos p.1 / Real.sin p.1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p (hp : Real.sin p.1 * Real.exp p.2 = 0)
    have hs : Real.sin p.1 = 0 := by
      rcases mul_eq_zero.1 hp with h | h
      · exact h
      · exact absurd h (Real.exp_pos _).ne'
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
    show Real.sin (2 * p.1 + Real.pi / 2 + Real.arctan p.2)
      * Real.exp (-Real.log (Real.cos (Real.arctan p.2))) = 1
    have hcpos := Real.cos_arctan_pos p.2
    have e1 : 2 * p.1 + Real.pi / 2 + Real.arctan p.2
        = Real.arctan p.2 + Real.pi / 2 + k * (2 * Real.pi) := by rw [← hk]; ring
    rw [e1, Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two, Real.exp_neg, Real.exp_log hcpos,
      mul_inv_cancel₀ hcpos.ne']
  · intro p (hp : Real.sin p.1 * Real.exp p.2 = 1)
    have hs : 0 < Real.sin p.1 := by
      by_contra hcon
      push Not at hcon
      have := mul_nonpos_of_nonpos_of_nonneg hcon (Real.exp_pos p.2).le
      linarith
    obtain ⟨k, hk⟩ := OMA.key p.1 hs
    show Real.sin ((p.1 - Real.pi / 2 - Real.arctan (-Real.cos p.1 / Real.sin p.1)) / 2)
      * Real.exp (-Real.cos p.1 / Real.sin p.1) = 0
    rw [hk]
    have e1 : (p.1 - Real.pi / 2 - (p.1 - Real.pi / 2 - k * (2 * Real.pi))) / 2 = k * Real.pi := by ring
    rw [e1, Real.sin_int_mul_pi, zero_mul]
  · intro p (hp : Real.sin p.1 * Real.exp p.2 = 0)
    have hs : Real.sin p.1 = 0 := by
      rcases mul_eq_zero.1 hp with h | h
      · exact h
      · exact absurd h (Real.exp_pos _).ne'
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
    have hcpos := Real.cos_arctan_pos p.2
    have e1 : 2 * p.1 + Real.pi / 2 + Real.arctan p.2
        = Real.arctan p.2 + Real.pi / 2 + k * (2 * Real.pi) := by rw [← hk]; ring
    have e2 : -Real.cos (2 * p.1 + Real.pi / 2 + Real.arctan p.2)
        / Real.sin (2 * p.1 + Real.pi / 2 + Real.arctan p.2) = p.2 := by
      rw [e1, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.sin_add_pi_div_two,
        Real.cos_add_pi_div_two, neg_neg, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    apply Prod.ext
    · show (2 * p.1 + Real.pi / 2 + Real.arctan p.2 - Real.pi / 2 - Real.arctan
        (-Real.cos (2 * p.1 + Real.pi / 2 + Real.arctan p.2)
          / Real.sin (2 * p.1 + Real.pi / 2 + Real.arctan p.2))) / 2 = p.1
      rw [e2]; ring
    · exact e2
  · intro p (hp : Real.sin p.1 * Real.exp p.2 = 1)
    have hs : 0 < Real.sin p.1 := by
      by_contra hcon
      push Not at hcon
      have := mul_nonpos_of_nonpos_of_nonneg hcon (Real.exp_pos p.2).le
      linarith
    obtain ⟨k, hk⟩ := OMA.key p.1 hs
    apply Prod.ext
    · show 2 * ((p.1 - Real.pi / 2 - Real.arctan (-Real.cos p.1 / Real.sin p.1)) / 2) + Real.pi / 2
        + Real.arctan (-Real.cos p.1 / Real.sin p.1) = p.1
      ring
    · show -Real.log (Real.cos (Real.arctan (-Real.cos p.1 / Real.sin p.1))) = p.2
      rw [hk, Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi_div_two]
      have h1 : Real.log (Real.sin p.1 * Real.exp p.2) = 0 := by rw [hp, Real.log_one]
      rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
  · have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        (2 * p.1 + Real.pi / 2 + Real.arctan p.2, -Real.log (Real.cos (Real.arctan p.2)))) := by
      have ha : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.arctan p.2) :=
        Real.contDiff_arctan.comp contDiff_snd
      have hl : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.log (Real.cos (Real.arctan p.2))) :=
        (Real.contDiff_cos.comp ha).log (fun p => (Real.cos_arctan_pos p.2).ne')
      exact (((contDiff_const.mul contDiff_fst).add contDiff_const).add ha).prodMk hl.neg
    exact hc.contMDiff.contMDiffOn
  · intro p (hp : Real.sin p.1 * Real.exp p.2 = 1)
    have hs : Real.sin p.1 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hp
      exact zero_ne_one hp
    have hy : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => -Real.cos p.1 / Real.sin p.1) p :=
      ((Real.contDiff_cos.comp contDiff_fst).neg.contDiffAt).div
        (Real.contDiff_sin.comp contDiff_fst).contDiffAt hs
    have hat : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.arctan (-Real.cos p.1 / Real.sin p.1)) p :=
      Real.contDiff_arctan.contDiffAt.comp p hy
    have hψ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
        ((p.1 - Real.pi / 2 - Real.arctan (-Real.cos p.1 / Real.sin p.1)) / 2,
          -Real.cos p.1 / Real.sin p.1)) p :=
      (((contDiffAt_fst.sub contDiffAt_const).sub hat).div_const 2).prodMk hy
    exact hψ.contMDiffAt.contMDiffWithinAt

theorem OMA.Rone (a : ℝ) : AreDiffeomorphic (E := ℝ × ℝ) (M := ℝ × ℝ) (OMA.Z a) (OMA.Z 1) := by
  have hpos : ∀ a : ℝ, 0 < a → AreDiffeomorphic (E := ℝ × ℝ) (M := ℝ × ℝ) (OMA.Z a) (OMA.Z 1) := by
    intro a ha
    have h := OMA.Rtranslate a (Real.log (1 / a))
    rw [Real.exp_log (by positivity), mul_one_div_cancel ha.ne'] at h
    exact h
  rcases lt_trichotomy a 0 with h | h | h
  · exact OMA.Rtrans _ _ _ (OMA.Rshift a) (hpos (-a) (by linarith))
  · rw [h]; exact OMA.Rzero
  · exact hpos a h

theorem OMA.fibres (a b : ℝ) :
    AreDiffeomorphic (E := ℝ × ℝ) (M := ℝ × ℝ)
      ((fun p : ℝ × ℝ => Real.sin p.1 * Real.exp p.2) ⁻¹' {a})
      ((fun p : ℝ × ℝ => Real.sin p.1 * Real.exp p.2) ⁻¹' {b}) :=
  OMA.Rtrans _ _ _ (OMA.Rone a) (OMA.Rsymm _ _ (OMA.Rone b))

theorem OMA.solution : type_of% @OMA.S_mo_408559.main := by
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, ℝ × ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ℝ, inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun p => Real.sin p.1 * Real.exp p.2, ?_, ?_, ?_, ?_⟩
  · exact (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.1 * Real.exp p.2).contMDiff
  · intro x
    rw [mfderiv_eq_fderiv]
    have hne := OMA.fderiv_ne x
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (fun p : ℝ × ℝ => Real.sin p.1 * Real.exp p.2) x v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (ContinuousLinearMap.ext hcon)
    intro (y : ℝ)
    refine ⟨(y / fderiv ℝ (fun p : ℝ × ℝ => Real.sin p.1 * Real.exp p.2) x v) • v, ?_⟩
    show fderiv ℝ (fun p : ℝ × ℝ => Real.sin p.1 * Real.exp p.2) x
      ((y / fderiv ℝ (fun p : ℝ × ℝ => Real.sin p.1 * Real.exp p.2) x v) • v) = y
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  · exact OMA.fibres
  · intro hB
    obtain ⟨EF, _, _, _, F, _, _, _, e, he, -, -⟩ := hB 0
    exact OMA.notBundle _ (fun p => rfl) F e he
