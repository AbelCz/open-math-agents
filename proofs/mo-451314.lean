import OMAStatements.S_mo_451314

-- Problem: Lattices where complete joins/meets are countable joins/meets
-- Upstream: formal-conjectures statements/mo-451314.lean:0 (declaration OMA.S_mo_451314.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set in
theorem ccc_sup_451314 (L : Type) [CompleteBooleanAlgebra L]
    (h : ∀ A : Set L, (⊥ : L) ∉ A → A.PairwiseDisjoint id → A.Countable) (S : Set L) :
    ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
  classical
  set T : Set L := {t | t ≠ ⊥ ∧ ∃ s ∈ S, t ≤ s} with hT
  set F : Set (Set L) := {A | A ⊆ T ∧ A.PairwiseDisjoint id} with hF
  obtain ⟨m, hm⟩ := zorn_subset F (by
    intro c hcF hc
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · intro x hx
      obtain ⟨a, hac, hxa⟩ := hx
      exact (hcF hac).1 hxa
    · intro x hx y hy hxy
      obtain ⟨a, hac, hxa⟩ := hx
      obtain ⟨b, hbc, hyb⟩ := hy
      rcases hc.total hac hbc with hab | hba
      · exact (hcF hbc).2 (hab hxa) hyb hxy
      · exact (hcF hac).2 hxa (hba hyb) hxy)
  have hmF : m ∈ F := hm.1
  have hcount : m.Countable := h m (fun hb => (hmF.1 hb).1 rfl) hmF.2
  have hex : ∀ a ∈ m, ∃ s ∈ S, a ≤ s := fun a ha => (hmF.1 ha).2
  choose! g hg using hex
  refine ⟨g '' m, ?_, hcount.image g, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact (hg a ha).1
  · apply le_antisymm
    · apply sSup_le_sSup
      rintro _ ⟨a, ha, rfl⟩; exact (hg a ha).1
    · apply sSup_le
      intro s hs
      by_contra hns
      set t := s ⊓ (sSup (g '' m))ᶜ with ht
      have htle : t ≤ (sSup (g '' m))ᶜ := inf_le_right
      have hts : t ≤ s := inf_le_left
      have htne : t ≠ ⊥ := by
        intro h0
        apply hns
        have : Disjoint s (sSup (g '' m))ᶜ := disjoint_iff.2 h0
        exact disjoint_compl_right_iff.1 this
      have htT : t ∈ T := ⟨htne, s, hs, hts⟩
      have hdis : ∀ a ∈ m, Disjoint t a := by
        intro a ha
        have : a ≤ sSup (g '' m) := (hg a ha).2.trans (le_sSup ⟨a, ha, rfl⟩)
        exact Disjoint.mono htle this disjoint_compl_left
      have hins : insert t m ∈ F := by
        refine ⟨insert_subset htT hmF.1, hmF.2.insert fun j hj hne => ?_⟩
        exact hdis j hj
      have hsub := hm.2 hins (subset_insert t m)
      have htm : t ∈ m := hsub (mem_insert t m)
      have : t ≤ sSup (g '' m) := (hg t htm).2.trans (le_sSup ⟨t, htm, rfl⟩)
      have hb : t ≤ ⊥ := by
        calc t ≤ sSup (g '' m) ⊓ (sSup (g '' m))ᶜ := le_inf this htle
          _ = ⊥ := inf_compl_eq_bot
      exact htne (le_bot_iff.1 hb)

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by
  intro L _
  constructor
  · intro H A hbot hdis
    by_contra hnc
    obtain ⟨⟨C, hCS, hCc, hCs⟩, _⟩ := H A
    have hne : ¬ A ⊆ C := fun hsub => hnc ((hCc.mono hsub))
    obtain ⟨a, haA, haC⟩ := not_subset.1 hne
    have hale : a ≤ sSup C := by rw [hCs]; exact le_sSup haA
    have h0 : a ⊓ sSup C = ⊥ := by
      rw [inf_sSup_eq]
      simp only [iSup_eq_bot]
      intro c hc
      have hca : a ≠ c := fun e => haC (e ▸ hc)
      exact disjoint_iff.1 (hdis haA (hCS hc) hca)
    rw [inf_eq_left.2 hale] at h0
    exact hbot (h0 ▸ haA)
  · intro h S
    refine ⟨ccc_sup_451314 L h S, ?_⟩
    obtain ⟨C, hCS, hCc, hCs⟩ := ccc_sup_451314 L h (Compl.compl '' S)
    refine ⟨Compl.compl '' C, ?_, hCc.image _, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hCS hc
      simpa using hs
    · apply compl_injective
      rw [compl_sInf', compl_sInf', Set.image_image]
      simpa using hCs
