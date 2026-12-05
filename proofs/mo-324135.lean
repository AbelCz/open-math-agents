import OMAStatements.S_mo_324135
import Mathlib

open OMA.S_mo_324135 in
theorem OMA.solution : type_of% @OMA.S_mo_324135.main := by
  refine ⟨by simp [omega, a, f], by simp [omega, b, g], ?_, ?_, by simp [volume, omega, a, f, b, g], ?_⟩
  · rintro x ⟨h2, h3⟩ ⟨h0, h1⟩
    ext i
    fin_cases i
    · simpa [h2] using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  · intro x
    refine ⟨x 0 - x 2, x 1, x 2, x 3, ?_⟩
    ext i
    fin_cases i <;> simp [a, f, b, g]
  · rintro ⟨J, ⟨hsq, hom, hpos⟩, hJA, hJB⟩
    have ha0 : a ≠ 0 := by
      intro h
      have := congrFun h 0
      simp [a] at this
    have hb0 : b ≠ 0 := by
      intro h
      have := congrFun h 0
      simp [b] at this
    obtain ⟨hA2, hA3⟩ := hJA a (by simp [A, a])
    obtain ⟨hB0, hB1⟩ := hJB b (by simp [B, b])
    have a0 : a 0 = 1 := by simp [a]
    have a1 : a 1 = 0 := by simp [a]
    have a2 : a 2 = 0 := by simp [a]
    have a3 : a 3 = 0 := by simp [a]
    have b0 : b 0 = 1 := by simp [b]
    have b1 : b 1 = 0 := by simp [b]
    have b2 : b 2 = 1 := by simp [b]
    have b3 : b 3 = 0 := by simp [b]
    have g0 : g 0 = 0 := by simp [g]
    have g1 : g 1 = 0 := by simp [g]
    have g2 : g 2 = 0 := by simp [g]
    have g3 : g 3 = 1 := by simp [g]
    have h1 := hom a b
    have h2 := hpos a ha0
    have h3 := hpos b hb0
    have h5 := hom a g
    simp only [omega] at h1 h2 h3 h5
    rw [a0, a1, a2, a3, b0, b1, b2, b3, hA2, hA3, hB1] at h1
    rw [a0, a1, a2, a3] at h2
    rw [b0, b1, b2, b3, hB1] at h3
    rw [a0, a1, a2, a3, g0, g1, g2, g3, hA2, hA3] at h5
    have hjb0 : J b 0 = 0 := by
      have : J a 1 * J b 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have hjb2 : J b 2 = 0 := by rw [← hB0]; exact hjb0
    have hjb : J b = (J b 3) • g := by
      ext i
      fin_cases i <;> simp [g, hjb0, hB1, hjb2]
    have h4 := hsq b
    rw [hjb, map_smul] at h4
    have c0 := congrFun h4 0
    have c1 := congrFun h4 1
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, b0, b1] at c0 c1
    have hq : 0 < J b 3 := by linarith
    have hg1 : J g 1 = 0 := by
      rcases mul_eq_zero.mp (by linarith : J b 3 * J g 1 = 0) with h | h
      · linarith
      · exact h
    rw [hg1] at h5
    have hg0 : J g 0 = 0 := by
      have : J a 1 * J g 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    rw [hg0] at c0
    linarith
