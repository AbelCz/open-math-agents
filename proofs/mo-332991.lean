import OMAStatements.S_mo_332991

-- Problem: Recover unknown vectors with dot-product queries
-- Upstream: formal-conjectures statements/mo-332991.lean:0 (declaration OMA.S_mo_332991.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_332991.main := by
  intro d n
  constructor
  · refine ⟨fun _ l => EuclideanSpace.single l 1, ?_⟩
    intro v v' h
    funext i
    ext l
    have := h i l
    simpa [EuclideanSpace.inner_single_left] using this
  · intro k hk q
    obtain ⟨i, hi⟩ : ∃ i, k i < d := by
      by_contra hc
      push_neg at hc
      have : n * d ≤ ∑ i, k i := by
        calc n * d = ∑ _i : Fin n, d := by simp
          _ ≤ ∑ i, k i := Finset.sum_le_sum fun i _ => hc i
      omega
    set U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range (q i)) with hU
    have hlt : Module.finrank ℝ U < d := by
      calc Module.finrank ℝ U ≤ Fintype.card (Fin (k i)) := finrank_range_le_card (q i)
        _ = k i := by simp
        _ < d := hi
    have hUtop : U ≠ ⊤ := by
      intro h
      have : Module.finrank ℝ U = d := by
        rw [h, finrank_top]; simp
      omega
    have hbot : Uᗮ ≠ ⊥ := fun h => hUtop (Submodule.orthogonal_eq_bot_iff.1 h)
    obtain ⟨w, hwU, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ w)ᗮ with hW
    have hWtop : W ≠ ⊤ := by
      intro h
      have : w ∈ W := by rw [h]; trivial
      have h2 : inner ℝ w w = 0 := (Submodule.mem_orthogonal _ _).1 this w (Submodule.mem_span_singleton_self w)
      exact hw0 (inner_self_eq_zero.1 h2)
    have hqW : ∀ l, q i l ∈ W := by
      intro l
      rw [hW, Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      have h1 : inner ℝ (q i l) w = 0 := by
        exact (Submodule.mem_orthogonal _ _).1 hwU _ (Submodule.subset_span ⟨l, rfl⟩)
      rw [inner_smul_left]
      rw [real_inner_comm (q i l) w, h1, mul_zero]
    refine ⟨i, W, hWtop, reflection W, ?_⟩
    intro v hv hinj hvi hne
    refine ⟨Function.update v i (reflection W (v i)), ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [hv]
      · simp [Function.update_of_ne hj, hv]
    · intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · subst ha
        simp [Function.update_of_ne hb] at hab
        exact absurd hab.symm (hne b hb)
      · subst hb
        simp [Function.update_of_ne ha] at hab
        exact absurd hab (hne a ha)
      · simp [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact hinj hab
    · intro h
      have := congrFun h i
      simp only [Function.update_self] at this
      exact hvi ((reflection_eq_self_iff _).1 this)
    · intro j l
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        have : reflection W (q j l) = q j l := (reflection_eq_self_iff _).2 (hqW l)
        conv_lhs => rw [← this]
        exact LinearIsometryEquiv.inner_map_map _ _ _
      · simp [Function.update_of_ne hj]
