import OMAStatements.S_arxiv_2602_14019
import Mathlib

-- Credit: @AbelCz
theorem gronwall_main : ∀ (μ A B C D : ℝ) (f : ℝ → ℝ), 0 ≤ μ → μ < 1 / 2 → 0 ≤ A → 0 < B → 0 ≤ C → 0 ≤ D →
    ContinuousOn f (Set.Ici 0) → (∀ t, 0 ≤ t → 0 ≤ f t) →
    (∀ t, 0 ≤ t → f t ≤ A + B * (∫ s in (0 : ℝ)..t, f s / (1 + s) ^ (1 / 2 - μ)) +
      C * (1 + t) ^ D) →
    ∀ t, 0 ≤ t → f t ≤ Real.exp (B / (μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2)) * (A + C * (1 + t) ^ D) := by
  intro μ A B C D f hμ0 hμ1 hA hB hC hD hfc hf0 hineq T hT
  set c : ℝ := μ + 1 / 2 with hc
  set e : ℝ := 1 / 2 - μ with he
  have hcpos : 0 < c := by rw [hc]; linarith
  have hepos : 0 < e := by rw [he]; linarith
  have hce : c - 1 = -e := by rw [hc, he]; ring
  -- continuous extension
  set ω : ℝ → ℝ := fun s => f (max s 0) / (1 + max s 0) ^ e with hω
  have hωc : Continuous ω := by
    have h1 : Continuous fun s : ℝ => f (max s 0) :=
      hfc.comp_continuous (by fun_prop) (fun s => le_max_right s 0)
    have h2 : Continuous fun s : ℝ => (1 + max s 0) ^ e := by
      apply Continuous.rpow_const (by fun_prop)
      intro s; right; exact hepos.le
    apply h1.div h2
    intro s
    have : 0 < 1 + max s 0 := by have := le_max_right s 0; linarith
    exact (Real.rpow_pos_of_pos this e).ne'
  set F : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, ω s with hF
  have hFd : ∀ t, HasDerivAt F (ω t) t := fun t => (hωc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hFeq : ∀ t, 0 ≤ t → F t = ∫ s in (0 : ℝ)..t, f s / (1 + s) ^ e := by
    intro t ht
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    simp only [hω, max_eq_left hs.1]
  set gT : ℝ := A + C * (1 + T) ^ D with hgT
  have hgT0 : 0 ≤ gT := by
    have : 0 ≤ (1 + T) ^ D := Real.rpow_nonneg (by linarith) D
    rw [hgT]; positivity
  set W : ℝ → ℝ := fun t => ((1 + t) ^ c - 1) / c with hW
  have hWd : ∀ t, 0 ≤ t → HasDerivAt W ((1 + t) ^ (-e)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h2 := (h1.rpow_const (p := c) (Or.inl (by linarith))).sub_const 1 |>.div_const c
    have : (1 * c * (1 + t) ^ (c - 1)) / c = (1 + t) ^ (-e) := by
      rw [hce]; field_simp
    rw [this] at h2
    exact h2
  set ψ : ℝ → ℝ := fun t => (gT + B * F t) * Real.exp (-(B * W t)) with hψ
  have hψd : ∀ t, 0 ≤ t → HasDerivAt ψ
      ((B * ω t) * Real.exp (-(B * W t)) +
        (gT + B * F t) * (Real.exp (-(B * W t)) * (-(B * (1 + t) ^ (-e))))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => gT + B * F t) (B * ω t) t := ((hFd t).const_mul B).const_add gT
    have h2 : HasDerivAt (fun t => Real.exp (-(B * W t))) (Real.exp (-(B * W t)) * (-(B * (1 + t) ^ (-e)))) t :=
      (((hWd t ht).const_mul B).neg).exp
    exact h1.mul h2
  have hanti : AntitoneOn ψ (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · intro t ht
      exact (hψd t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hψd t ht.1.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hψd t ht.1.le).deriv]
      have htpos : 0 < t := ht.1
      have hmax : max t 0 = t := max_eq_left htpos.le
      have hωt : ω t = f t / (1 + t) ^ e := by simp only [hω, hmax]
      have hfle : f t ≤ gT + B * F t := by
        have := hineq t htpos.le
        rw [← hFeq t htpos.le] at this
        have hpow : (1 + t) ^ D ≤ (1 + T) ^ D :=
          Real.rpow_le_rpow (by linarith) (by linarith [ht.2]) hD
        have : C * (1 + t) ^ D ≤ C * (1 + T) ^ D := mul_le_mul_of_nonneg_left hpow hC
        linarith
      have hpos : 0 < (1 + t) ^ e := Real.rpow_pos_of_pos (by linarith) e
      have hneg : (1 + t) ^ (-e) = ((1 + t) ^ e)⁻¹ := Real.rpow_neg (by linarith) e
      rw [hωt, hneg]
      have hexp := Real.exp_pos (-(B * W t))
      have key : (B * (f t / (1 + t) ^ e)) * Real.exp (-(B * W t)) +
          (gT + B * F t) * (Real.exp (-(B * W t)) * (-(B * ((1 + t) ^ e)⁻¹))) =
          B * ((1 + t) ^ e)⁻¹ * Real.exp (-(B * W t)) * (f t - (gT + B * F t)) := by
        field_simp
        ring
      rw [key]
      have : 0 ≤ B * ((1 + t) ^ e)⁻¹ * Real.exp (-(B * W t)) := by positivity
      nlinarith
  have hψT : ψ T ≤ ψ 0 := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hψ0 : ψ 0 = gT := by
    simp [hψ, hF, hW]
  -- conclude
  have hfT : f T ≤ gT + B * F T := by
    have := hineq T hT
    rw [← hFeq T hT] at this
    have : C * (1 + T) ^ D ≤ C * (1 + T) ^ D := le_rfl
    linarith
  have hexp := Real.exp_pos (-(B * W T))
  have h1 : (gT + B * F T) * Real.exp (-(B * W T)) ≤ gT := by
    have h := hψT
    rw [hψ0] at h
    exact h
  have h2 : gT + B * F T ≤ gT * Real.exp (B * W T) := by
    have : Real.exp (B * W T) * Real.exp (-(B * W T)) = 1 := by
      rw [← Real.exp_add]; simp
    have hep := Real.exp_pos (B * W T)
    calc gT + B * F T = (gT + B * F T) * Real.exp (-(B * W T)) * Real.exp (B * W T) := by
          rw [mul_assoc, mul_comm (Real.exp (-(B * W T))), this]; ring
      _ ≤ gT * Real.exp (B * W T) := mul_le_mul_of_nonneg_right h1 hep.le
  have h3 : Real.exp (B * W T) ≤ Real.exp (B / c * (1 + T) ^ c) := by
    apply Real.exp_le_exp.2
    have : B * W T ≤ B / c * (1 + T) ^ c := by
      simp only [hW]
      have : 0 ≤ B / c := by positivity
      calc B * (((1 + T) ^ c - 1) / c) = B / c * (1 + T) ^ c - B / c := by field_simp
        _ ≤ B / c * (1 + T) ^ c := by linarith
    exact this
  calc f T ≤ gT * Real.exp (B * W T) := hfT.trans h2
    _ ≤ gT * Real.exp (B / c * (1 + T) ^ c) := mul_le_mul_of_nonneg_left h3 hgT0
    _ = _ := by rw [mul_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := gronwall_main
