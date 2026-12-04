import OMAStatements.S_arxiv_2611_14110

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V V' _ _ _ _ _ ε ε' h h'
  refine ⟨fun a b v hv => ?_, fun Φ h2 h3 => ?_⟩
  · have h0 := h (v - a * b) (fun c => by rw [sub_mul, map_sub, hv c, sub_self])
    exact sub_eq_zero.mp h0
  · have hmul : ∀ a b, Φ (a * b) = Φ a * Φ b := by
      intro a b
      apply sub_eq_zero.mp
      apply h'
      intro c'
      obtain ⟨c, rfl⟩ := Φ.surjective c'
      rw [sub_mul, map_sub, h2, h3, sub_self]
    refine ⟨hmul, ?_⟩
    have h1 : ∀ w : V', Φ 1 * w = w := by
      intro w
      obtain ⟨c, rfl⟩ := Φ.surjective w
      rw [← hmul, one_mul]
    have h4 := h1 1
    rwa [mul_one] at h4
