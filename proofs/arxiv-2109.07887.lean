import OMAStatements.S_arxiv_2109_07887

-- Problem: Perverse sheaves on varieties with large fundamental groups
-- Upstream: formal-conjectures statements/arxiv-2109.07887.lean:0 (declaration OMA.S_arxiv_2109_07887.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07887.main := by
  intro V _ _ J R complex skew₁ skew₂ bianchi k1 k2
  have hRxx : ∀ x z w, R x x z w = 0 := fun x z w => by
    have := skew₁ x x z w; linarith
  have hB : ∀ x y, R x (J x) y (J y) = R x y x y + R x (J y) x (J y) := by
    intro x y
    have h1 := bianchi x y (J x) (J y)
    have h2 := k2 x y x y
    have h3 := k1 (-(J y)) x x (J y)
    have h4 := skew₁ (J y) x x (J y)
    have h5 := skew₁ (J x) x y (J y)
    have e : ∀ a z w u, R (-a) z w u = -R a z w u := by
      intro a z w u
      have h := map_add R (-a) a
      rw [neg_add_cancel, map_zero] at h
      have h' := congrArg (fun F => F z w u) h
      simp only [LinearMap.add_apply, LinearMap.zero_apply] at h'
      linarith
    rw [e] at h3
    simp only [map_neg, complex, neg_neg] at h3
    linarith
  have hprop : ∀ x v, (∃ a : ℝ, v = a • x) → R x v x v = 0 := by
    rintro x v ⟨a, rfl⟩
    simp [hRxx]
  have hnot : ∀ x y : V, x ≠ 0 → y ≠ 0 → ¬ ((∃ a : ℝ, y = a • x) ∧ (∃ b : ℝ, J y = b • x)) := by
    rintro x y hx hy ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    have ha : a ≠ 0 := fun h => hy (by simp [h])
    rw [map_smul] at hb
    have hJ : J x = (b / a) • x := by
      have : a • J x = a • ((b / a) • x) := by
        rw [hb, smul_smul]; congr 1; field_simp
      exact smul_right_injective V ha this
    have h2 : -x = ((b / a) ^ 2) • x := by
      rw [← complex x, hJ, map_smul, hJ, smul_smul, sq]
    have : (1 + (b / a) ^ 2) • x = 0 := by
      rw [add_smul, one_smul, ← h2]; simp
    rcases smul_eq_zero.1 this with h | h
    · have : 0 < 1 + (b / a) ^ 2 := by positivity
      linarith
    · exact hx h
  refine ⟨fun H x y hx hy => ?_, fun H x y hx hy => ?_⟩
  · rw [hB]
    have t1 : R x y x y ≤ 0 := by
      by_cases hp : ∃ a : ℝ, y = a • x
      · rw [hprop x y hp]
      · exact H x y hx hp
    have t2 : R x (J y) x (J y) ≤ 0 := by
      by_cases hp : ∃ a : ℝ, J y = a • x
      · rw [hprop x _ hp]
      · exact H x _ hx hp
    linarith
  · rw [hB]
    by_cases hp : ∃ a : ℝ, y = a • x
    · have hq : ¬ ∃ a : ℝ, J y = a • x := fun hq => hnot x y hx hy ⟨hp, hq⟩
      have t1 : R x y x y = 0 := hprop x y hp
      have t2 := H x _ hx hq
      linarith
    · have t1 := H x y hx hp
      have t2 : R x (J y) x (J y) ≤ 0 := by
        by_cases hq : ∃ a : ℝ, J y = a • x
        · rw [hprop x _ hq]
        · exact (H x _ hx hq).le
      linarith


