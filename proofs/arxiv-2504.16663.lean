import OMAStatements.S_arxiv_2504_16663
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2504_16663 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16663.main := by
  intro B _ n a x
  classical
  let lit : (Fin (n + 1) → Bool) → Fin (n + 1) → B := fun ε i => if ε i then a i else (a i)ᶜ
  have hcell : ∀ ε, cell a ε = Finset.univ.inf (lit ε) := fun ε => rfl
  have L1 : ∀ ε δ, ε ≠ δ → Disjoint (cell a ε) (cell a δ) := by
    intro ε δ hne
    obtain ⟨i, hi⟩ : ∃ i, ε i ≠ δ i := by
      by_contra h; push Not at h; exact hne (funext h)
    have h1 : cell a ε ≤ lit ε i := Finset.inf_le (Finset.mem_univ i)
    have h2 : cell a δ ≤ lit δ i := Finset.inf_le (Finset.mem_univ i)
    have h3 : Disjoint (lit ε i) (lit δ i) := by
      simp only [lit]
      cases hε : ε i <;> cases hδ : δ i
      · simp [hε, hδ] at hi
      · simp only [Bool.false_eq_true, if_false, if_true]; exact disjoint_compl_left
      · simp only [Bool.false_eq_true, if_false, if_true]; exact disjoint_compl_right
      · simp [hε, hδ] at hi
    exact h3.mono h1 h2
  have L2 : ∀ J : Finset (Fin (n + 1)),
      (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (fun ε => J.inf (lit ε)) = ⊤ := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.inf_empty]
      exact Finset.sup_const Finset.univ_nonempty _
    | insert j J hj ih =>
      apply top_le_iff.1
      rw [← ih]
      apply Finset.sup_le
      intro ε _
      have hcongr : ∀ b, J.inf (lit (Function.update ε j b)) = J.inf (lit ε) := by
        intro b
        apply Finset.inf_congr rfl
        intro i hi
        have : i ≠ j := fun h => hj (h ▸ hi)
        simp [lit, Function.update_of_ne this]
      have key : J.inf (lit ε) = (a j ⊓ J.inf (lit ε)) ⊔ ((a j)ᶜ ⊓ J.inf (lit ε)) := by
        rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
      rw [key]
      apply sup_le
      · refine le_trans ?_ (Finset.le_sup (f := fun ε => (insert j J).inf (lit ε))
          (Finset.mem_univ (Function.update ε j true)))
        rw [Finset.inf_insert, hcongr]
        simp [lit]
      · refine le_trans ?_ (Finset.le_sup (f := fun ε => (insert j J).inf (lit ε))
          (Finset.mem_univ (Function.update ε j false)))
        rw [Finset.inf_insert, hcongr]
        simp [lit]
  have L2' : (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (cell a) = ⊤ := L2 Finset.univ
  have L3 : ∀ i, a i = ((Finset.univ : Finset (Fin (n + 1) → Bool)).filter
      (fun ε => ε i = true)).sup (cell a) := by
    intro i
    apply le_antisymm
    · calc a i = a i ⊓ ⊤ := (inf_top_eq _).symm
        _ = a i ⊓ (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (cell a) := by rw [L2']
        _ = (Finset.univ : Finset (Fin (n + 1) → Bool)).sup (fun ε => a i ⊓ cell a ε) := by
          rw [Finset.sup_inf_distrib_left]
        _ ≤ _ := by
          apply Finset.sup_le
          intro ε _
          by_cases hε : ε i = true
          · exact inf_le_right.trans (Finset.le_sup (f := cell a) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hε⟩))
          · have : cell a ε ≤ (a i)ᶜ := by
              have h1 : cell a ε ≤ lit ε i := Finset.inf_le (Finset.mem_univ i)
              simpa [lit, hε] using h1
            have h2 : a i ⊓ cell a ε ≤ ⊥ := by
              calc a i ⊓ cell a ε ≤ a i ⊓ (a i)ᶜ := inf_le_inf_left _ this
                _ = ⊥ := inf_compl_eq_bot
            exact h2.trans bot_le
    · apply Finset.sup_le
      intro ε hε
      have hε' : ε i = true := (Finset.mem_filter.1 hε).2
      have h1 : cell a ε ≤ lit ε i := Finset.inf_le (Finset.mem_univ i)
      simpa [lit, hε'] using h1
  constructor
  · intro hx
    refine BooleanSubalgebra.closure_bot_sup_induction
      (p := fun x _ => ∃ s : Finset (Fin (n + 1) → Bool), x = s.sup (cell a)) ?_ ?_ ?_ ?_ hx
    · rintro x ⟨i, rfl⟩
      exact ⟨_, L3 i⟩
    · exact ⟨∅, by simp⟩
    · rintro x hx y hy ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s ∪ t, by rw [Finset.sup_union]⟩
    · rintro x hx ⟨s, rfl⟩
      have hc : IsCompl (s.sup (cell a)) ((Finset.univ \ s).sup (cell a)) := by
        constructor
        · apply Finset.disjoint_sup_left.2
          intro i hi
          apply Finset.disjoint_sup_right.2
          intro k hk
          apply L1
          intro h
          rw [Finset.mem_sdiff] at hk
          exact hk.2 (h ▸ hi)
        · rw [codisjoint_iff, ← Finset.sup_union, Finset.union_sdiff_of_subset (Finset.subset_univ s)]
          exact L2'
      exact ⟨Finset.univ \ s, hc.compl_eq⟩
  · rintro ⟨s, rfl⟩
    have hlit : ∀ ε i, lit ε i ∈ BooleanSubalgebra.closure (Set.range a) := by
      intro ε i
      simp only [lit]
      split_ifs
      · exact BooleanSubalgebra.subset_closure ⟨i, rfl⟩
      · exact BooleanSubalgebra.compl_mem (BooleanSubalgebra.subset_closure ⟨i, rfl⟩)
    refine Finset.sup_induction BooleanSubalgebra.bot_mem
      (fun x hx y hy => BooleanSubalgebra.sup_mem hx hy) (fun ε _ => ?_)
    rw [hcell]
    exact Finset.inf_induction BooleanSubalgebra.top_mem
      (fun x hx y hy => BooleanSubalgebra.inf_mem hx hy) (fun i _ => hlit ε i)
