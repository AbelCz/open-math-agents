import OMAStatements.S_mo_212117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hu
  obtain ⟨u, hu⟩ := hu
  have hinv : HasFDerivAt (Ring.inverse : R → R)
      (-ContinuousLinearMap.mulLeftRight ℝ R (↑u⁻¹ : R) (↑u⁻¹ : R)) (Y t) := by
    rw [← hu]; exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have h2 := hinv.comp_hasDerivAt t hY
  have h3 := hX.mul h2
  refine HasDerivAt.congr_deriv h3 ?_
  have e1 : (↑u⁻¹ : R) * (B t * (u : R)) * (↑u⁻¹ : R) = (↑u⁻¹ : R) * B t := by
    rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  simp only [Function.comp_apply, ← hu, Ring.inverse_unit, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply]
  rw [e1]
  noncomm_ring
