import OMAStatements.S_mo_182360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk hs
  refine ⟨by ring, ?_, fun t => ⟨?_, ?_⟩⟩
  · by_contra h
    push_neg at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hb : b = 0 := by linarith
    have hkd : k * d = 0 := by linarith
    have hkc : k * c = 0 := h4
    have hd : d = 0 := by
      rcases mul_eq_zero.mp hkd with h | h
      · exact absurd h hk.ne'
      · exact h
    have hc : c = 0 := by
      rcases mul_eq_zero.mp hkc with h | h
      · exact absurd h hk.ne'
      · exact h
    subst hb hc hd
    simp [h2] at hs
  · have h := Real.sin_sq_add_cos_sq t
    linear_combination (a ^ 2 + b ^ 2) * h
  · have h := Real.sin_sq_add_cos_sq (k * t)
    linear_combination (c ^ 2 + d ^ 2) * h
