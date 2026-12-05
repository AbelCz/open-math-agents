import OMAStatements.S_mo_403044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := by
  intro V
  constructor
  · intro v hv
    obtain ⟨a, b, c⟩ := v
    have hv' : a + b + c = 0 := hv
    refine ⟨(a, b), ?_, ?_⟩
    · ext <;> simp <;> linarith
    · rintro ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, _⟩ := h
      ext <;> simp <;> linarith
  · intro v hv hne l h
    obtain ⟨a, b, c⟩ := v
    have hv' : a + b + c = 0 := hv
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    -- c = l a, a = l b, b = l c
    have h3' : a = l * b := h2
    have hc : c = l * a := h1
    have hb : b = l * c := h3
    have hl : a * (l ^ 3 - 1) = 0 := by
      have : a = l * (l * (l * a)) := by rw [← hc, ← hb, ← h3']
      nlinarith
    by_cases ha : a = 0
    · apply hne
      have hc0 : c = 0 := by rw [hc, ha]; ring
      have hb0 : b = 0 := by rw [hb, hc0]; ring
      simp [ha, hb0, hc0]
    · have hl3 : l ^ 3 = 1 := by
        rcases mul_eq_zero.mp hl with h | h
        · exact absurd h ha
        · linarith
      have hl1 : l = 1 := by nlinarith [sq_nonneg (l - 1), sq_nonneg (l + 1), sq_nonneg l]
      subst hl1
      have : a = b := by linarith
      have : a = c := by linarith
      apply ha
      linarith
