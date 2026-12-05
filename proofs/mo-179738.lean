import OMAStatements.S_mo_179738

open OMA.S_mo_179738

theorem OMA.solution : type_of% @OMA.S_mo_179738.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      unfold plateau
      split_ifs <;> first | linarith | (exfalso; linarith) | skip
    · unfold plateau; norm_num
    · unfold plateau; norm_num
  · intro a b c d e f ⟨h1, h2, h3, h4⟩ ⟨g1, g2, g3, g4⟩
    refine ⟨⟨by positivity, by nlinarith, by nlinarith, by nlinarith⟩, ?_⟩
    intro x
    unfold plateau
    split_ifs <;> simp
  · intro a b c ⟨h1, h2, h3, h4⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    intro x
    unfold plateau
    split_ifs <;> first | (exfalso; linarith) | ring | skip
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
    have h0 := congrFun h (3/10)
    have h1 := congrFun h (1/2)
    have h2 := congrFun h (7/10)
    simp only [plateau] at h0 h1 h2
    norm_num at h0 h1 h2
    simp [h0, h1, h2]
