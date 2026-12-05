import OMAStatements.S_mo_293371

open OMA.S_mo_293371 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hmap : ∀ y : ℝ, Real.sqrt 2 ≤ y → Real.sqrt 2 ≤ f y := by
    intro y hy
    unfold f
    split_ifs with h
    · exact Real.sqrt_le_sqrt h
    · push_neg at h
      have : y ≤ y / (2 - y) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      linarith
  have h0 : Real.sqrt 2 ≤ (1 + Real.sqrt 5) / 2 := by
    have a : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have b : (2 : ℝ) ≤ Real.sqrt 5 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
    linarith
  have hall : ∀ n : ℕ, Real.sqrt 2 ≤ x n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      show Real.sqrt 2 ≤ f^[n + 1] _
      rw [Function.iterate_succ_apply']
      exact hmap _ ih
  refine ⟨fun n _ => hall n, ?_, ?_⟩
  · have := hall 11
    intro h; linarith
  · intro h
    have := (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
    obtain ⟨n, hn⟩ := this
    have := hall n
    linarith
