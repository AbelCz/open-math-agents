import OMAStatements.S_mo_377343

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hr
  have hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    intro i; rcases hx i with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if 0 < c i then c i else 0) - c i * x i := by
      intro i _
      obtain ⟨h0, h1⟩ := hx01 i
      split_ifs with hc
      · nlinarith
      · nlinarith
    have hsum : ∑ i, ((if 0 < c i then c i else 0) - c i * x i) = 0 := by
      rw [Finset.sum_sub_distrib, hr, h, Finset.sum_filter]; ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
    constructor
    · intro i hc
      have := hz i (Finset.mem_univ _)
      rw [if_pos hc] at this
      rcases hx i with h | h
      · rw [h] at this; linarith
      · exact h
    · intro i hc
      have := hz i (Finset.mem_univ _)
      rw [if_neg (by linarith)] at this
      rcases hx i with h | h
      · exact h
      · rw [h] at this; linarith
  · intro h
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ c i * x i - (if c i < 0 then c i else 0) := by
      intro i _
      obtain ⟨h0, h1⟩ := hx01 i
      split_ifs with hc
      · nlinarith
      · nlinarith
    have hsum : ∑ i, (c i * x i - (if c i < 0 then c i else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, hr, h, Finset.sum_filter]; ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
    constructor
    · intro i hc
      have := hz i (Finset.mem_univ _)
      rw [if_pos hc] at this
      rcases hx i with h | h
      · rw [h] at this; linarith
      · exact h
    · intro i hc
      have := hz i (Finset.mem_univ _)
      rw [if_neg (by linarith)] at this
      rcases hx i with h | h
      · exact h
      · rw [h] at this; linarith
  · intro h0 hc i hi
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ c i * x i :=
      fun i _ => mul_nonneg (hc i) (hx01 i).1
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hr.trans h0)
    have := hz i (Finset.mem_univ _)
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  · intro h0 hc i hi
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ -(c i * x i) := by
      intro i _
      have := hc i
      have := (hx01 i).1
      nlinarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by
      rw [Finset.sum_neg_distrib, hr, h0, neg_zero])
    have := hz i (Finset.mem_univ _)
    rcases mul_eq_zero.mp (neg_eq_zero.mp this) with h | h
    · linarith
    · exact h
