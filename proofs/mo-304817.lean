import OMAStatements.S_mo_304817
import Mathlib

open OMA.S_mo_304817

private lemma feasible (a b c : ℤ) (h0 : 0 < a ^ 2 + b ^ 2 + c ^ 2) (h5 : a ^ 2 + b ^ 2 + c ^ 2 ≤ 5)
    (t : ℝ) (ht : 0 ≤ t) (h1 : |t * (-34 / 39) - a| ≤ 1 / 2) (h2 : |t * (-14 / 39) - b| ≤ 1 / 2)
    (h3 : |t * (-13 / 39) - c| ≤ 1 / 2) :
    (a = -1 ∧ b = -1 ∧ c = -1) ∨ (a = -1 ∧ b = -1 ∧ c = 0) ∨ (a = -1 ∧ b = 0 ∧ c = 0) := by
  have ha : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg c]
  have hb : -2 ≤ b ∧ b ≤ 2 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg c]
  have hc : -2 ≤ c ∧ c ≤ 2 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  obtain ⟨h3a, h3b⟩ := abs_le.mp h3
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | (exfalso; omega)
    | (exfalso; push_cast at h1a h1b h2a h2b h3a h3b; linarith)
    | simp

private lemma scoreVal (z : Fin 3 → ℤ) :
    score (![-34 / 39, -14 / 39, -13 / 39] : Fin 3 → ℝ) z =
      (-34 / 39 * (z 0 : ℝ) + -14 / 39 * (z 1 : ℝ) + -13 / 39 * (z 2 : ℝ)) /
        Real.sqrt (((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 : ℤ) : ℝ) := by
  simp [score, normSq, Fin.sum_univ_three]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by
  intro h
  have hx : ∑ i, (![-34 / 39, -14 / 39, -13 / 39] : Fin 3 → ℝ) i ^ 2 = 1 := by
    simp [Fin.sum_univ_three]; norm_num
  have hr : (0 : ℝ) < Real.sqrt 5 := by positivity
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hz0 : admissible (Real.sqrt 5) (![-2, -1, 0] : Fin 3 → ℤ) := by
    refine ⟨by simp [normSq, Fin.sum_univ_three], ?_⟩
    simp [normSq, Fin.sum_univ_three, h5]
  obtain ⟨y, ⟨hy0, hy5⟩, hmax, t, ht0, htb⟩ := h 3 _ (Real.sqrt 5) hx hr ⟨_, hz0⟩
  have hy5' : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 ≤ 5 := by
    have : ((normSq y : ℤ) : ℝ) ≤ 5 := by rw [← h5]; exact hy5
    have : normSq y ≤ 5 := by exact_mod_cast this
    simpa [normSq, Fin.sum_univ_three] using this
  have hy0' : 0 < (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
    simpa [normSq, Fin.sum_univ_three] using hy0
  have hfe := feasible (y 0) (y 1) (y 2) hy0' hy5' t ht0 (by simpa using htb 0)
    (by simpa using htb 1) (by simpa using htb 2)
  have hs := hmax _ hz0
  rw [scoreVal, scoreVal] at hs
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p5 : 0 < Real.sqrt 5 := hr
  have p3 : 0 < Real.sqrt 3 := by positivity
  have p2 : 0 < Real.sqrt 2 := by positivity
  have e0 : ((![-2, -1, 0] : Fin 3 → ℤ) 0) = -2 := rfl
  have e1 : ((![-2, -1, 0] : Fin 3 → ℤ) 1) = -1 := rfl
  have e2 : ((![-2, -1, 0] : Fin 3 → ℤ) 2) = 0 := rfl
  rw [e0, e1, e2] at hs
  rcases hfe with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · rw [ha, hb, hc] at hs
    norm_num at hs
    rw [div_le_div_iff₀ p5 p3] at hs
    have := pow_le_pow_left₀ (by positivity) hs 2
    nlinarith
  · rw [ha, hb, hc] at hs
    norm_num at hs
    rw [div_le_div_iff₀ p5 p2] at hs
    have := pow_le_pow_left₀ (by positivity) hs 2
    nlinarith
  · rw [ha, hb, hc] at hs
    norm_num at hs
    rw [div_le_div_iff₀ p5 (by norm_num)] at hs
    have := pow_le_pow_left₀ (by positivity) hs 2
    nlinarith
