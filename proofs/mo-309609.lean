import OMAStatements.S_mo_309609
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hu
  set u0 := PowerSeries.constantCoeff u with hu0
  let w : PowerSeries k := u * PowerSeries.C (u0⁻¹)
  have hw : PowerSeries.constantCoeff w = 1 := by
    simp [w, hu0]
    exact mul_inv_cancel₀ hu
  have hmem : ∀ a : PowerSeries k, PowerSeries.constantCoeff a = 0 →
      a ∈ Ideal.span {(PowerSeries.X : PowerSeries k)} := by
    intro a ha
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]; exact ha
  obtain ⟨a, ha, hmema⟩ := HenselianRing.is_henselian (R := PowerSeries k)
    (I := Ideal.span {(PowerSeries.X : PowerSeries k)})
    (Polynomial.X ^ 2 - Polynomial.C w) (Polynomial.monic_X_pow_sub_C w (by norm_num)) 1 (by
      simp
      apply hmem; simp [hw]) (by
      simp [Polynomial.derivative_sub]
      have : IsUnit (2 : k) := Ne.isUnit h2
      have h' := this.map (PowerSeries.C (R := k))
      rw [map_ofNat] at h'
      have h'' := h'.map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k)}))
      rw [map_ofNat] at h''
      first | exact h'' | (rw [one_add_one_eq_two]; exact h''))
  have hca : PowerSeries.constantCoeff a = 1 := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hmema
    simpa [sub_eq_zero] using hmema
  refine ⟨a, hca, ?_⟩
  have h1 : a ^ 2 = w := by
    simpa [sub_eq_zero] using ha
  rw [h1]
  simp only [w]
  rw [mul_comm u]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
