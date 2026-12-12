import OMAReductions.R_Transcendental_transcendental_gompertzConstant_R1

-- Step: hypothesis H1 of reduction Transcendental.transcendental_gompertzConstant.R1
-- Credit: @AbelCz
-- The substitution t = u + 1 maps Ioi 1 to Ioi 0 (measure preserving) and turns
-- exp(-t)/t into exp(-1) * exp(-u)/(u+1); the exp 1 prefactor cancels exp(-1).

open MeasureTheory Real Set

theorem OMA.solution : OMA.R_Transcendental_transcendental_gompertzConstant_R1.H1 := by
  unfold OMA.R_Transcendental_transcendental_gompertzConstant_R1.H1 gompertzConstant
  have hmp : MeasurePreserving (fun u : ℝ => u + 1)
      (volume.restrict (Set.Ioi 0)) (volume.restrict (Set.Ioi 1)) := by
    have h0 : (fun u : ℝ => u + 1) ⁻¹' (Set.Ioi (1:ℝ)) = Set.Ioi 0 := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
    have hh := (measurePreserving_add_right (volume : Measure ℝ) 1).restrict_preimage
      (s := Set.Ioi (1:ℝ)) measurableSet_Ioi
    rwa [h0] at hh
  have hemb : MeasurableEmbedding (fun u : ℝ => u + 1) :=
    (MeasurableEquiv.addRight (1:ℝ)).measurableEmbedding
  have htrans : (∫ (t:ℝ) in Set.Ioi 1, Real.exp (-t) / t)
      = ∫ (u:ℝ) in Set.Ioi 0, Real.exp (-(u+1)) / (u+1) :=
    (hmp.integral_comp hemb (fun t => Real.exp (-t) / t)).symm
  rw [htrans]
  have hfac : (∫ (u:ℝ) in Set.Ioi 0, Real.exp (-(u+1)) / (u+1))
      = Real.exp (-1) * ∫ (u:ℝ) in Set.Ioi 0, Real.exp (-u) / (u+1) := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro u _
    dsimp only
    rw [show -(u+1) = -u + -1 by ring, Real.exp_add]
    ring
  rw [hfac]
  have hcol : -Real.exp 1 * (Real.exp (-1) * ∫ (u:ℝ) in Set.Ioi 0, Real.exp (-u) / (u+1))
      = -(Real.exp 1 * Real.exp (-1)) * ∫ (u:ℝ) in Set.Ioi 0, Real.exp (-u) / (u+1) := by ring
  rw [hcol, ← Real.exp_add]
  norm_num
