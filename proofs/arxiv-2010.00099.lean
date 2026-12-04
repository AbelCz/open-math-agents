import OMAStatements.S_arxiv_2010_00099

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00099.main := by
  intro n V D _ _ δ split iterate
  intro graded coradical
  have up : ∀ (k : ℕ) (i : Fin (n + 1)) (x : V i), δ k i x = 0 →
      ∀ j, k ≤ j → δ j i x = 0 := by
    intro k i x hx j hj
    induction j, hj using Nat.le_induction with
    | base => exact hx
    | succ j hj ih => rw [iterate j i, AddMonoidHom.comp_apply, ih, map_zero]
  have h1 : ∀ k, graded k ⊆ coradical k := by
    intro k a ha
    have ha' : ∀ i : Fin (n + 1), k < i.val → a i = 0 := ha
    show ∀ i, δ k i (a i) = 0
    intro i
    by_cases hi : k < i.val
    · rw [ha' i hi, map_zero]
    · funext w
      exfalso
      have h2 : ∀ s : Finset (Fin (k + 1)), s.card ≤ ∑ j ∈ s, w.val j := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert b s hb ih =>
          rw [Finset.sum_insert hb, Finset.card_insert_of_notMem hb]
          have := w.property.1 b
          omega
      have h3 := h2 Finset.univ
      rw [w.property.2, Finset.card_univ, Fintype.card_fin] at h3
      omega
  refine ⟨h1, fun hinj k => Set.Subset.antisymm (h1 k) ?_⟩
  intro a ha
  have ha' : ∀ i, δ k i (a i) = 0 := ha
  show ∀ i : Fin (n + 1), k < i.val → a i = 0
  intro i hi
  apply hinj i (by omega)
  rw [map_zero]
  exact up k i (a i) (ha' i) (i.val - 1) (by omega)
