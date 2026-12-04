import OMAStatements.S_arxiv_1910_02916

namespace OMA.Aux1910

open OMA.S_arxiv_1910_02916

theorem key (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    gain c1 c2 c3 ≤ 2 * vol c1 c2 c3 + (vol c1 c2 c3) ^ 2 / 3 ∨
      gain c1 c2 c3 ≤ (vol c1 c2 c3) ^ 2 := by
  have hs : 0 ≤ c3 ^ 3 := by positivity
  have hb : 0 ≤ 3 * c2 ^ 2 := by positivity
  have ha : 0 ≤ 3 * c1 := by positivity
  have hcross : 0 ≤ (3 * c1) * (3 * c2 ^ 2) + (3 * c1) * c3 ^ 3 + (3 * c2 ^ 2) * c3 ^ 3 := by
    positivity
  have e1 : 2 * vol c1 c2 c3 + (vol c1 c2 c3) ^ 2 / 3 - gain c1 c2 c3 =
      2 * c2 ^ 2 * (3 - 2 * c2) + (2 / 3) * c3 ^ 3 * (3 - c3 ^ 3) +
        (2 / 3) * ((3 * c1) * (3 * c2 ^ 2) + (3 * c1) * c3 ^ 3 + (3 * c2 ^ 2) * c3 ^ 3) := by
    unfold vol gain; ring
  have e2 : (vol c1 c2 c3) ^ 2 - gain c1 c2 c3 =
      (2 / 3) * (3 * c1) ^ 2 + 2 * (3 * c1) * (3 * c2 ^ 2 + c3 ^ 3 - 1) +
        (6 * c2 ^ 4 - 4 * c2 ^ 3) + 2 * (3 * c2 ^ 2) * c3 ^ 3 := by
    unfold vol gain; ring
  by_cases hc2 : c2 ≤ 3 / 2
  · by_cases hc3 : c3 ^ 3 ≤ 3
    · left
      have t1 : 0 ≤ 2 * c2 ^ 2 * (3 - 2 * c2) := mul_nonneg (by positivity) (by linarith)
      have t2 : 0 ≤ (2 / 3) * c3 ^ 3 * (3 - c3 ^ 3) := mul_nonneg (by positivity) (by linarith)
      linarith
    · right
      push_neg at hc3
      have t1 : 0 ≤ 2 * (3 * c1) * (3 * c2 ^ 2 + c3 ^ 3 - 1) :=
        mul_nonneg (by positivity) (by linarith)
      have t2 : 0 ≤ (6 * c2 ^ 4 - 4 * c2 ^ 3) + 2 * (3 * c2 ^ 2) * c3 ^ 3 := by
        have : 0 ≤ c2 ^ 2 * (6 * c2 ^ 2 + (18 - 4 * c2)) :=
          mul_nonneg (by positivity) (by nlinarith)
        have h' : 2 * (3 * c2 ^ 2) * 3 ≤ 2 * (3 * c2 ^ 2) * c3 ^ 3 :=
          mul_le_mul_of_nonneg_left hc3.le (by positivity)
        nlinarith
      have t3 : 0 ≤ (2 / 3) * (3 * c1) ^ 2 := by positivity
      linarith
  · right
    push_neg at hc2
    have hb' : 1 ≤ 3 * c2 ^ 2 := by nlinarith
    have t1 : 0 ≤ 2 * (3 * c1) * (3 * c2 ^ 2 + c3 ^ 3 - 1) :=
      mul_nonneg (by positivity) (by linarith)
    have t2 : 0 ≤ 6 * c2 ^ 4 - 4 * c2 ^ 3 := by
      have : 0 ≤ c2 ^ 3 * (6 * c2 - 4) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have t3 : 0 ≤ (2 / 3) * (3 * c1) ^ 2 := by positivity
    have t4 : 0 ≤ 2 * (3 * c2 ^ 2) * c3 ^ 3 := by positivity
    linarith

end OMA.Aux1910

open OMA.Aux1910 OMA.S_arxiv_1910_02916 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916.main := by
  intro δ hδ
  have hsq : Real.sqrt (9 + 3 * δ) ^ 2 = 9 + 3 * δ := Real.sq_sqrt (by positivity)
  have hs3 : 3 ≤ Real.sqrt (9 + 3 * δ) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have p2 : δ ≤ gain ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 ∧
      vol ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 = Real.sqrt (9 + 3 * δ) - 3 := by
    constructor
    · unfold gain; nlinarith
    · unfold vol; ring
  have hc6 : (δ ^ ((1:ℝ) / 6)) ^ 6 = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have hc3 : (δ ^ ((1:ℝ) / 6)) ^ 3 = Real.sqrt δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, Real.sqrt_eq_rpow]; norm_num
  have p3 : δ ≤ gain 0 0 (δ ^ ((1:ℝ) / 6)) ∧ vol 0 0 (δ ^ ((1:ℝ) / 6)) = Real.sqrt δ := by
    constructor
    · unfold gain; rw [hc6]; norm_num
    · unfold vol; rw [hc3]; norm_num
  refine ⟨?_, p2, p3⟩
  apply IsLeast.csInf_eq
  constructor
  · rcases le_total (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) with h | h
    · rw [min_eq_left h]
      exact ⟨(Real.sqrt (9 + 3 * δ) - 3) / 3, 0, 0, by linarith, le_rfl, le_rfl, p2.1, p2.2.symm⟩
    · rw [min_eq_right h]
      exact ⟨0, 0, δ ^ ((1:ℝ) / 6), le_rfl, le_rfl, by positivity, p3.1, p3.2.symm⟩
  · rintro v ⟨c1, c2, c3, h1, h2, h3, hg, rfl⟩
    have hv : 0 ≤ vol c1 c2 c3 := by unfold vol; positivity
    rw [min_le_iff]
    rcases key c1 c2 c3 h1 h2 h3 with h | h
    · left
      rw [sub_le_iff_le_add, Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    · right
      rw [Real.sqrt_le_iff]
      exact ⟨hv, by linarith⟩
