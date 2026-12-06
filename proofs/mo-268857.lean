import OMAStatements.S_mo_268857

open OMA.S_mo_268857 Set in
theorem part1 : ∀ (X : Type*) [TopologicalSpace X] [IrreducibleSpace X], HausdorffExponentials X := by
  intro X _ _ Y _ _
  obtain ⟨x0⟩ := (IrreducibleSpace.isIrreducible_univ X).nonempty
  have hconst : ∀ (k : X → Y), Continuous k → ∀ x, k x = k x0 := by
    intro k hk x
    have h1 : IsPreirreducible (k '' Set.univ) :=
      (IrreducibleSpace.isIrreducible_univ X).isPreirreducible.image k hk.continuousOn
    exact h1.subsingleton ⟨x, Set.mem_univ _, rfl⟩ ⟨x0, Set.mem_univ _, rfl⟩
  refine ⟨⟨fun p => p.1, continuous_fst⟩, fun Z _ f => ?_⟩
  have hf : ∀ z x, f (z, x) = f (z, x0) := fun z x =>
    hconst (fun x => f (z, x)) (f.continuous.comp (Continuous.prodMk_right z)) x
  refine ⟨⟨fun z => f (z, x0), f.continuous.comp (Continuous.prodMk_left x0)⟩, fun z x => ?_, ?_⟩
  · exact (hf z x).symm
  · intro g' hg'
    ext z
    have := hg' z x0
    simpa using this

open OMA.S_mo_268857 Set in
theorem part2 : ¬ @CoreCompact ℝ (cocountable ℝ) := by
  intro hcc
  obtain ⟨V, hVo, hxV, hV⟩ := @hcc (Set.univ) (Or.inr (by simp)) 0 (Set.mem_univ _)
  have hVne : V ≠ ∅ := fun h => by simp [h] at hxV
  have hVc : Vᶜ.Countable := hVo.resolve_left hVne
  have hinf : V.Infinite := by
    intro hfin
    have : (Set.univ : Set ℝ).Countable := by
      have : (Set.univ : Set ℝ) = V ∪ Vᶜ := by simp
      rw [this]; exact hfin.countable.union hVc
    exact Set.not_countable_univ this
  let e := hinf.natEmbedding
  let C : ℕ → Set ℝ := fun n => {y | ∃ k, n ≤ k ∧ y = (e k : ℝ)}
  have hC : ∀ n, (C n).Countable := fun n =>
    (Set.countable_range (fun k : ℕ => (e k : ℝ))).mono (by rintro y ⟨k, _, rfl⟩; exact ⟨k, rfl⟩)
  have hdir : Directed (· ⊆ ·) (fun n : ℕ => (C n)ᶜ) := by
    intro m n
    refine ⟨max m n, ?_, ?_⟩
    · intro y hy hyC
      apply hy
      obtain ⟨k, hk, rfl⟩ := hyC
      exact ⟨k, le_trans (le_max_left _ _) hk, rfl⟩
    · intro y hy hyC
      apply hy
      obtain ⟨k, hk, rfl⟩ := hyC
      exact ⟨k, le_trans (le_max_right _ _) hk, rfl⟩
  obtain ⟨n, hn⟩ := hV ℕ (fun n => (C n)ᶜ) hdir
    (fun n => Or.inr (by simpa using hC n))
    (by
      intro y _
      simp only [Set.mem_iUnion, Set.mem_compl_iff]
      by_cases h : ∃ k, y = (e k : ℝ)
      · obtain ⟨k, rfl⟩ := h
        refine ⟨k + 1, ?_⟩
        rintro ⟨j, hj, hjk⟩
        have := e.injective (Subtype.ext hjk)
        omega
      · refine ⟨0, ?_⟩
        rintro ⟨j, _, hj⟩
        exact h ⟨j, hj⟩)
  have := hn (e n).2
  exact this ⟨n, le_rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_268857.main := by
  refine ⟨part1, ?_, part2⟩
  letI : TopologicalSpace ℝ := OMA.S_mo_268857.cocountable ℝ
  have hpre : PreirreducibleSpace ℝ := by
    refine ⟨?_⟩
    intro u v hu hv ⟨a, _, ha⟩ ⟨b, _, hb⟩
    have hu' : uᶜ.Countable := (hu : IsOpen u).resolve_left (fun h => by simp [h] at ha)
    have hv' : vᶜ.Countable := (hv : IsOpen v).resolve_left (fun h => by simp [h] at hb)
    by_contra hne
    have : (Set.univ : Set ℝ).Countable := by
      have : (Set.univ : Set ℝ) ⊆ uᶜ ∪ vᶜ := by
        intro y _
        by_contra hy
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hy
        exact hne ⟨y, Set.mem_univ _, hy.1, hy.2⟩
      exact (hu'.union hv').mono this
    exact Set.not_countable_univ this
  haveI := hpre
  haveI : IrreducibleSpace ℝ := ⟨⟨0⟩⟩
  exact part1 ℝ
