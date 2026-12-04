import OMAStatements.S_arxiv_2201_06543

open OMA.S_arxiv_2201_06543 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543.main := by
  intro A I k S hcov
  classical
  have pj_cons_mem : ∀ (T : Set A) (a : A) (w : List A), a ∈ T →
      project T (a :: w) = a :: project T w := by
    intro T a w h; simp [project, h]
  have pj_cons_not : ∀ (T : Set A) (a : A) (w : List A), a ∉ T →
      project T (a :: w) = project T w := by
    intro T a w h; simp [project, h]
  have pj_append : ∀ (T : Set A) (x y : List A),
      project T (x ++ y) = project T x ++ project T y := by
    intro T x y; simp [project]
  have mem_pj : ∀ (T : Set A) (b : A) (w : List A), b ∈ project T w ↔ b ∈ w ∧ b ∈ T := by
    intro T b w; simp [project]
  have pj_nil : ∀ (T : Set A), project T [] = [] := by
    intro T; simp [project]
  have cover : ∀ a, ∃ i, a ∈ S i := by
    intro a
    obtain ⟨i, hi, -⟩ := (hcov a a).1 (I.irrefl)
    exact ⟨i, hi⟩
  have L1 : ∀ (a : A) (x y : List A), Relation.EqvGen (Swap I) x y →
      Relation.EqvGen (Swap I) (a :: x) (a :: y) := by
    intro a x y h
    induction h with
    | rel x y hxy =>
      obtain ⟨pre, c, d, post, hcd⟩ := hxy
      exact Relation.EqvGen.rel _ _ (Swap.step (a :: pre) c d post hcd)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have L2 : ∀ (a : A) (p q : List A), (∀ b ∈ p, I.Adj a b) →
      Relation.EqvGen (Swap I) (p ++ a :: q) (a :: (p ++ q)) := by
    intro a p q
    induction p with
    | nil => intro _; exact Relation.EqvGen.refl _
    | cons b p ih =>
      intro h
      have h1 := L1 b _ _ (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))
      have h2 : Swap I (b :: a :: (p ++ q)) (a :: b :: (p ++ q)) :=
        Swap.step [] b a (p ++ q) (h b List.mem_cons_self).symm
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ h2)
  intro u v
  constructor
  · intro h i
    induction h with
    | rel x y hxy =>
      obtain ⟨pre, c, d, post, hcd⟩ := hxy
      have hnot : ¬ (c ∈ S i ∧ d ∈ S i) := by
        intro hh
        exact (hcov c d).2 ⟨i, hh⟩ hcd
      rw [pj_append, pj_append]
      congr 1
      by_cases hc : c ∈ S i
      · have hd : d ∉ S i := fun hd => hnot ⟨hc, hd⟩
        rw [pj_cons_mem _ _ _ hc, pj_cons_not _ _ _ hd, pj_cons_not _ _ _ hd, pj_cons_mem _ _ _ hc]
      · by_cases hd : d ∈ S i
        · rw [pj_cons_not _ _ _ hc, pj_cons_mem _ _ _ hd, pj_cons_mem _ _ _ hd, pj_cons_not _ _ _ hc]
        · rw [pj_cons_not _ _ _ hc, pj_cons_not _ _ _ hd, pj_cons_not _ _ _ hd, pj_cons_not _ _ _ hc]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · induction u generalizing v with
    | nil =>
      intro h
      cases v with
      | nil => exact Relation.EqvGen.refl _
      | cons b v =>
        obtain ⟨i, hi⟩ := cover b
        have := h i
        rw [pj_nil, pj_cons_mem _ _ _ hi] at this
        exact absurd this (by simp)
    | cons a u ih =>
      intro h
      obtain ⟨i0, hi0⟩ := cover a
      have hav : a ∈ v := by
        have h0 := h i0
        rw [pj_cons_mem _ _ _ hi0] at h0
        have : a ∈ project (S i0) v := by rw [← h0]; exact List.mem_cons_self
        exact ((mem_pj _ _ _).1 this).1
      obtain ⟨p, q, rfl, hap⟩ := List.eq_append_cons_of_mem hav
      have hind : ∀ b ∈ p, I.Adj a b := by
        intro b hb
        by_contra hadj
        obtain ⟨i, hai, hbi⟩ := (hcov a b).1 hadj
        have h0 := h i
        rw [pj_cons_mem _ _ _ hai, pj_append] at h0
        have hbp : b ∈ project (S i) p := (mem_pj _ _ _).2 ⟨hb, hbi⟩
        cases hpp : project (S i) p with
        | nil => rw [hpp] at hbp; simp at hbp
        | cons c r =>
          rw [hpp] at h0
          have hc : c ∈ project (S i) p := by rw [hpp]; exact List.mem_cons_self
          have hac : a = c := by
            simp only [List.cons_append, List.cons.injEq] at h0
            exact h0.1
          exact hap (hac ▸ ((mem_pj _ _ _).1 hc).1)
      have hproj : ∀ i, project (S i) u = project (S i) (p ++ q) := by
        intro i
        have h0 := h i
        rw [pj_append] at h0 ⊢
        by_cases hai : a ∈ S i
        · have hp : project (S i) p = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro b hb
            obtain ⟨hb1, hb2⟩ := (mem_pj _ _ _).1 hb
            exact (hcov a b).2 ⟨i, hai, hb2⟩ (hind b hb1)
          rw [pj_cons_mem _ _ _ hai, pj_cons_mem _ _ _ hai, hp] at h0
          rw [hp]
          simpa using h0
        · rw [pj_cons_not _ _ _ hai, pj_cons_not _ _ _ hai] at h0
          exact h0
      exact Relation.EqvGen.trans _ _ _ (L1 a _ _ (ih _ hproj))
        (Relation.EqvGen.symm _ _ (L2 a p q hind))
