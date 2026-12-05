import OMAStatements.S_mo_301754

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1a : 0 < 1 + a := by linarith
  constructor
  · intro h
    split_ifs with hc
    · rcases le_total 0 (g + w) with h1 | h1
      · rw [max_eq_right h1] at h
        rw [eq_div_iff h1a.ne']; nlinarith
      · rw [max_eq_left h1] at h
        have : w = f := by linarith
        subst this
        have : a * 0 = 0 := by ring
        rw [eq_div_iff h1a.ne']; nlinarith
    · rcases le_total 0 (g + w) with h1 | h1
      · rw [max_eq_right h1] at h
        exfalso
        have hw : w * (1 + a) = f - a * g := by nlinarith
        have : (g + w) * (1 + a) = f + g := by nlinarith
        nlinarith
      · rw [max_eq_left h1] at h; linarith
  · intro h
    split_ifs at h with hc
    · have hw : w * (1 + a) = f - a * g := by rw [h]; field_simp
      have : (g + w) * (1 + a) = f + g := by nlinarith
      have h0 : 0 ≤ g + w := by
        by_contra hn; push_neg at hn; nlinarith
      rw [max_eq_right h0]; nlinarith
    · subst h
      have h0 : g + w < 0 := by linarith
      rw [max_eq_left h0.le]; ring
