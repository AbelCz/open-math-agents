import OMAStatements.S_arxiv_2608_16737

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16737.main := by
  intro h b hb k
  classical
  -- tangent line inequality
  have tang : ∀ (k : ℕ) (x u : ℝ), 0 ≤ x → 0 ≤ u →
      u ^ (k + 1) + (k + 1) * u ^ k * (x - u) ≤ x ^ (k + 1) := by
    intro k x u hx hu
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : x * (u ^ (k + 1) + (k + 1) * u ^ k * (x - u)) ≤ x * x ^ (k + 1) :=
        mul_le_mul_of_nonneg_left ih hx
      have h2 : 0 ≤ (k + 1 : ℝ) * u ^ k * (x - u) ^ 2 := by positivity
      have h3 : x ^ (k + 1 + 1) = x * x ^ (k + 1) := by ring
      have h4 : x ^ (k + 1 + 1) - (u ^ (k + 1 + 1) + ((k : ℝ) + 1 + 1) * u ^ (k + 1) * (x - u)) =
          (x * x ^ (k + 1) - x * (u ^ (k + 1) + (k + 1) * u ^ k * (x - u))) +
            (k + 1 : ℝ) * u ^ k * (x - u) ^ 2 := by ring
      push_cast
      linarith
  have real : ∀ (n k : ℕ) (u t : ℝ), 0 ≤ u → 0 ≤ t →
      (n.choose (k + 1) : ℝ) * u ^ (k + 1) + t * ((n.choose k : ℝ) * u ^ k) ≤
        ((n + 1).choose (k + 1) : ℝ) * ((n * u + t) / (n + 1 : ℝ)) ^ (k + 1) := by
    intro n k u t hu ht
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hx : 0 ≤ (n * u + t) / (n + 1 : ℝ) := by positivity
    have h1 := tang k _ u hx hu
    have h2 : ((n + 1).choose (k + 1) : ℝ) = n.choose k + n.choose (k + 1) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    have h3 : ((n : ℝ) + 1) * n.choose k = (n + 1).choose (k + 1) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have h4 : (n * u + t) / (n + 1 : ℝ) - u = (t - u) / (n + 1) := by
      field_simp; ring
    have h5 : (0 : ℝ) ≤ ((n + 1).choose (k + 1) : ℝ) := by positivity
    have h6 := mul_le_mul_of_nonneg_left h1 h5
    rw [h4] at h6
    have h7 : ((n + 1).choose (k + 1) : ℝ) * ((k + 1) * u ^ k * ((t - u) / (n + 1))) =
        n.choose k * u ^ k * (t - u) := by
      have : ((n + 1).choose (k + 1) : ℝ) * ((k + 1) * u ^ k * ((t - u) / (n + 1))) =
          ((n + 1).choose (k + 1) * ((k : ℝ) + 1)) * u ^ k * (t - u) / (n + 1) := by ring
      rw [this, ← h3]; field_simp
    have h8 : u ^ (k + 1) = u * u ^ k := by ring
    rw [mul_add, h7] at h6
    rw [h2] at h6 ⊢
    nlinarith [h6, h8]
  have gen : ∀ (s : Finset (Fin h)) (k : ℕ),
      ∑ T ∈ s.powersetCard k, ∏ i ∈ T, b i ≤
        (s.card.choose k : ℝ) * ((∑ i ∈ s, b i) / s.card) ^ k := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro k
      cases k with
      | zero => simp
      | succ k => rw [Finset.powersetCard_eq_empty.2 (by simp)]; simp
    | insert a s ha ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image]
        · have e1 : ∑ T ∈ s.powersetCard k, ∏ i ∈ insert a T, b i =
              b a * ∑ T ∈ s.powersetCard k, ∏ i ∈ T, b i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT => ?_
            have : a ∉ T := fun h' => ha ((Finset.mem_powersetCard.1 hT).1 h')
            rw [Finset.prod_insert this]
          rw [e1, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
          have hS : ∑ i ∈ s, b i = s.card * ((∑ i ∈ s, b i) / s.card) := by
            by_cases hc : s.card = 0
            · have : s = ∅ := Finset.card_eq_zero.1 hc
              subst this; simp
            · field_simp
          have hu : 0 ≤ (∑ i ∈ s, b i) / s.card :=
            div_nonneg (Finset.sum_nonneg fun i _ => hb i) (Nat.cast_nonneg _)
          have r := real s.card k _ (b a) hu (hb a)
          have i1 := ih (k + 1)
          have i2 := mul_le_mul_of_nonneg_left (ih k) (hb a)
          rw [← hS] at r
          have e2 : b a + ∑ i ∈ s, b i = ∑ i ∈ s, b i + b a := by ring
          rw [e2]
          push_cast
          linarith
        · intro T hT T' hT' hTT'
          have h1 : a ∉ T := fun h' => ha ((Finset.mem_powersetCard.1 hT).1 h')
          have h2 : a ∉ T' := fun h' => ha ((Finset.mem_powersetCard.1 hT').1 h')
          have := congrArg (fun U => Finset.erase U a) hTT'
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro T hT hT'
          obtain ⟨T', -, rfl⟩ := Finset.mem_image.1 hT'
          exact ha ((Finset.mem_powersetCard.1 hT).1 (Finset.mem_insert_self a T'))
  simpa using gen Finset.univ k
