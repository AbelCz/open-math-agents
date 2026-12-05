import OMAStatements.S_mo_408227

open OMA.S_mo_408227

lemma clos_abs {R : Type} [Ring R] (B : Set R)
    (h : ∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) :
    ∀ r x : R, x ∈ AddSubgroup.closure B →
      r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B := by
  intro r x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨AddSubgroup.subset_closure (h r x hx).1, AddSubgroup.subset_closure (h r x hx).2⟩
  | zero => simp
  | add x y _ _ hx hy => 
      rw [mul_add, add_mul]
      exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  | neg x _ hx =>
      rw [mul_neg, neg_mul]
      exact ⟨neg_mem hx.1, neg_mem hx.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_408227.main := by
  refine ⟨fun R _ B => ⟨⟨?_, ?_⟩, clos_abs B⟩, ?_, ?_⟩
  · intro h
    refine ⟨B, ?_⟩
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx; exact ⟨x, hx, 1, 1, by simp⟩
    · rintro ⟨b, hb, r, s, rfl⟩
      exact (h s _ (h r b hb).2).1 |> fun _ => by
        have h1 := (h r b hb).1
        exact (h s _ h1).2
  · rintro ⟨C, rfl⟩ r b hb
    simp only [Set.mem_iUnion] at hb ⊢
    obtain ⟨c, hc, r', s', rfl⟩ := hb
    exact ⟨⟨c, hc, r * r', s', by simp [mul_assoc]⟩, ⟨c, hc, r', s' * r, by simp [mul_assoc]⟩⟩
  · intro K R _ _ _ B h
    have key : ∀ y, y ∈ Submodule.span K B → y ∈ AddSubgroup.closure B := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact AddSubgroup.subset_closure hx
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul a x _ hx =>
          have : a • x = algebraMap K R a * x := Algebra.smul_def a x
          rw [this]
          exact (clos_abs B h _ x hx).1
    ext x
    constructor
    · intro hx; exact key x hx
    · intro hx
      have : AddSubgroup.closure B ≤ (Submodule.span K B).toAddSubgroup :=
        (AddSubgroup.closure_le _).mpr Submodule.subset_span
      exact this hx
  · refine ⟨{p | p.1 = 0 ∨ p.2 = 0}, ?_, ?_, ?_⟩
    · rintro ⟨r1, r2⟩ ⟨b1, b2⟩ hb
      rcases hb with hb | hb
      · simp only [Set.mem_setOf_eq] at hb ⊢
        simp [hb]
      · simp only [Set.mem_setOf_eq] at hb ⊢
        simp [hb]
    · rw [eq_top_iff]
      rintro ⟨x, y⟩ -
      have h1 : ((x, 0) : ℚ × ℚ) ∈ Submodule.span ℚ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} :=
        Submodule.subset_span (Or.inr rfl)
      have h2 : ((0, y) : ℚ × ℚ) ∈ Submodule.span ℚ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} :=
        Submodule.subset_span (Or.inl rfl)
      have := add_mem h1 h2
      simpa using this
    · intro h
      have : ((1, 1) : ℚ × ℚ) ∈ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} := by rw [h]; trivial
      simp at this
