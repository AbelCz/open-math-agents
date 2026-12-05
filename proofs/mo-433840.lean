import OMAStatements.S_mo_433840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by simp, ?_⟩
  intro b hb h
  have h1 : b * star b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  have hpos : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb
  have h2 : (b * star b)⁻¹ = -1 := by rw [mul_inv]; exact h
  rw [h1] at h2
  have h3 : (Complex.normSq b : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have h4 : (Complex.normSq b : ℂ) = -1 := by
    have := congrArg (fun z => z⁻¹) h2
    simpa using this
  have h5 : Complex.normSq b = -1 := by exact_mod_cast h4
  linarith
