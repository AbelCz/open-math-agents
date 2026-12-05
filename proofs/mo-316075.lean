import OMAStatements.S_mo_316075

open MeasureTheory Filter Topology OMA.S_mo_316075

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  have hup : ∀ n, mean μ f (R n) ≤ C * mean μ f (B n) := by
    intro n
    have h1 : ∫ x in R n, f x ∂μ ≤ ∫ x in B n, f x ∂μ :=
      setIntegral_mono_set (hfi n) (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall (hsub n))
    have h0 : 0 ≤ ∫ x in B n, f x ∂μ := setIntegral_nonneg_of_ae_restrict (Filter.Eventually.of_forall hf)
    unfold mean
    have hm := hvol n
    calc (∫ x in R n, f x ∂μ) / (μ (R n)).toReal ≤ (∫ x in B n, f x ∂μ) / (μ (R n)).toReal :=
          div_le_div_of_nonneg_right h1 (hr n).le
      _ ≤ C * ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal) := by
          rw [← mul_div_assoc, div_le_div_iff₀ (hr n) (hb n)]
          nlinarith [mul_le_mul_of_nonneg_left hm h0]
  have hlo : ∀ n, 0 ≤ mean μ f (R n) := fun n =>
    div_nonneg (setIntegral_nonneg_of_ae_restrict (Filter.Eventually.of_forall hf)) (hr n).le
  have h2 : Tendsto (fun n => C * mean μ f (B n)) atTop (𝓝 0) := by
    simpa using hlim.const_mul C
  exact squeeze_zero hlo hup h2
