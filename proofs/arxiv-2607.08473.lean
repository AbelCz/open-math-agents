import OMAStatements.S_arxiv_2607_08473

open OMA.S_arxiv_2607_08473 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx hy hz hx1 hy1 hz1
  have h1x : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have h1y : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  have h1z : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hy1' : y - 1 ≠ 0 := sub_ne_zero.2 hy1
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have E3 : x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z) = (x - 1) * (z - 1) / (1 - y) := by
    field_simp
  have E2 : (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
      ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z) =
      (1 - y) / ((x - 1) * (z - 1) * (x * y ^ 2 * z)) := by
    have a1 : (1 - x) ^ 2 = (x - 1) ^ 2 := by ring
    have a2 : (1 - z) ^ 2 = (z - 1) ^ 2 := by ring
    have a3 : (y - 1) ^ 2 = (1 - y) ^ 2 := by ring
    rw [a1, a2, a3]
    field_simp
  refine ⟨?_, ?_⟩
  · unfold m007EdgeEquations
    rw [E3, E2]
    constructor
    · rintro ⟨e1, -, e3⟩
      refine ⟨e1, ?_⟩
      rw [div_eq_one_iff_eq h1y] at e3
      linear_combination e3
    · rintro ⟨e1, e⟩
      have e3 : (x - 1) * (z - 1) = 1 - y := by linear_combination e
      refine ⟨e1, ?_, ?_⟩
      · rw [e1, e3, mul_one, div_self h1y]
      · rw [e3, div_self h1y]
  · intro e1 e a b h1 h2 h3
    have ha : a = 0 := by
      by_contra ha
      have k1 : a * z * (y - 2 * x * (z - 1)) = 0 := by linear_combination h1 - (z - 1) * h2
      have k2 : a * x * (y - 2 * z * (x - 1)) = 0 := by linear_combination h3 - (x - 1) * h2
      have y1 : y = 2 * x * (z - 1) := by
        rcases mul_eq_zero.1 k1 with h | h
        · exact absurd h (mul_ne_zero ha hz)
        · linear_combination h
      have y2 : y = 2 * z * (x - 1) := by
        rcases mul_eq_zero.1 k2 with h | h
        · exact absurd h (mul_ne_zero ha hx)
        · linear_combination h
      have hxz : x = z := by linear_combination (1 / 2 : ℂ) * y1 - (1 / 2 : ℂ) * y2
      subst hxz
      have k3 : x * (3 * x - 4) = 0 := by linear_combination e - y1
      have x43 : x = 4 / 3 := by
        rcases mul_eq_zero.1 k3 with h | h
        · exact absurd h hx
        · linear_combination (1 / 3 : ℂ) * h
      rw [y1, x43] at e1
      norm_num at e1
    refine ⟨ha, ?_⟩
    rw [ha] at h2
    simpa using h2
