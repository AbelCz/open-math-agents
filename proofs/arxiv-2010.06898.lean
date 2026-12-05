import OMAStatements.S_arxiv_2010_06898

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06898.main := by
  intro a b c d hdet hc hpos x
  have hs : Real.sqrt ((d - a)^2 + 4 * b * c) ^ 2 = (d - a)^2 + 4 * b * c := Real.sq_sqrt hpos.le
  generalize Real.sqrt ((d - a)^2 + 4 * b * c) = s at hs ⊢
  have hc2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  constructor
  · rintro ⟨hne, h⟩
    rw [div_eq_iff hne] at h
    have hq : c * x ^ 2 + (d - a) * x - b = 0 := by linear_combination (-1) * h
    have hf : (2 * c * x + (d - a) - s) * (2 * c * x + (d - a) + s) = 0 := by
      linear_combination 4 * c * hq - hs
    rcases mul_eq_zero.mp hf with h2 | h2
    · left; rw [eq_div_iff hc2]; linarith
    · right; rw [eq_div_iff hc2]; linarith
  · intro h
    have hq : c * x ^ 2 + (d - a) * x - b = 0 := by
      have key : 4 * c * (c * x ^ 2 + (d - a) * x - b) = 0 := by
        rcases h with h | h
        · rw [eq_div_iff hc2] at h
          have e : x * (2 * c) - (a - d + s) = 0 := by linarith
          linear_combination (x * (2 * c) + (d - a) + s) * e + hs
        · rw [eq_div_iff hc2] at h
          have e : x * (2 * c) - (a - d - s) = 0 := by linarith
          linear_combination (x * (2 * c) + (d - a) - s) * e + hs
      exact (mul_eq_zero.mp key).resolve_left (mul_ne_zero (by norm_num) hc)
    have hne : c * x + d ≠ 0 := by
      intro h0
      have hb : a * x + b = 0 := by linear_combination x * h0 - hq
      have h3 : a * d - b * c = 0 := by linear_combination a * h0 - c * hb
      linarith
    refine ⟨hne, ?_⟩
    rw [div_eq_iff hne]
    linear_combination (-1) * hq
