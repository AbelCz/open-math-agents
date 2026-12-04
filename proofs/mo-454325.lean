import OMAStatements.S_mo_454325

-- Problem: G-topological spaces and locales
-- Upstream: formal-conjectures statements/mo-454325.lean:0 (declaration OMA.S_mo_454325.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_454325 in
theorem OMA.solution : type_of% @OMA.S_mo_454325.main := by
  intro X G hfin S T hS hT hST
  obtain ⟨U₀, hU₀S, hU₀T⟩ := Set.not_subset.mp hST
  have hU₀a : U₀ ∈ G.adm := hS.1 hU₀S
  obtain ⟨hTa, hTd, hTc⟩ := hT
  let P : Set (Set (Set X)) := {F | F ⊆ G.adm ∧ (∀ U ∈ F, ∀ W ∈ G.adm, U ⊆ W → W ∈ F) ∧
    (∀ U ∈ F, ∀ V ∈ F, U ∩ V ∈ F) ∧ Disjoint F T}
  have h0 : {W | W ∈ G.adm ∧ U₀ ⊆ W} ∈ P := by
    refine ⟨fun W h => h.1, fun U hU W hW hUW => ⟨hW, hU.2.trans hUW⟩,
      fun U hU V hV => ⟨G.inter_mem _ _ hU.1 hV.1, Set.subset_inter hU.2 hV.2⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro W ⟨hW, hUW⟩ hWT
    exact hU₀T (hTd W hWT U₀ hU₀a hUW)
  obtain ⟨F, hF0, hFmax⟩ := zorn_subset_nonempty P (by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · exact Set.sUnion_subset fun s hs => (hc hs).1
    · rintro U ⟨s, hs, hU⟩ W hW hUW
      exact ⟨s, hs, (hc hs).2.1 U hU W hW hUW⟩
    · rintro U ⟨s, hs, hU⟩ V ⟨t, ht, hV⟩
      rcases hchain.total hs ht with h | h
      · exact ⟨t, ht, (hc ht).2.2.1 U (h hU) V hV⟩
      · exact ⟨s, hs, (hc hs).2.2.1 U hU V (h hV)⟩
    · rw [Set.disjoint_left]
      rintro U ⟨s, hs, hU⟩ hUT
      exact Set.disjoint_left.mp (hc hs).2.2.2 hU hUT) _ h0
  obtain ⟨hFa, hFu, hFi, hFT⟩ := hFmax.prop
  have hU₀F : U₀ ∈ F := hF0 ⟨hU₀a, subset_rfl⟩
  have key : ∀ W ∈ G.adm, W ∉ F → ∃ V ∈ F, V ∩ W ∈ T := by
    intro W hW hWF
    by_contra hcon
    push_neg at hcon
    let F' : Set (Set X) := {Z | Z ∈ G.adm ∧ ∃ V ∈ F, V ∩ W ⊆ Z}
    have hF' : F' ∈ P := by
      refine ⟨fun Z h => h.1, ?_, ?_, ?_⟩
      · rintro U ⟨hU, V, hV, hVU⟩ Z hZ hUZ
        exact ⟨hZ, V, hV, hVU.trans hUZ⟩
      · rintro U ⟨hU, V, hV, hVU⟩ U' ⟨hU', V', hV', hVU'⟩
        refine ⟨G.inter_mem _ _ hU hU', V ∩ V', hFi V hV V' hV', ?_⟩
        intro x hx
        exact ⟨hVU ⟨hx.1.1, hx.2⟩, hVU' ⟨hx.1.2, hx.2⟩⟩
      · rw [Set.disjoint_left]
        rintro Z ⟨hZ, V, hV, hVZ⟩ hZT
        exact hcon V hV (hTd Z hZT _ (G.inter_mem _ _ (hFa hV) hW) hVZ)
    have hle : F ⊆ F' := fun Z hZ => ⟨hFa hZ, Z, hZ, Set.inter_subset_left⟩
    exact hWF (hFmax.le_of_ge hF' hle ⟨hW, U₀, hU₀F, Set.inter_subset_right⟩)
  have fin : ∀ C : Set (Set X), C.Finite → (∀ W ∈ C, W ∈ G.adm ∧ W ∉ F) →
      ∃ V ∈ F, ∀ W ∈ C, V ∩ W ∈ T := by
    intro C hC
    induction C, hC using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨U₀, hU₀F, by simp⟩
    | @insert a s _ _ ih =>
      intro h
      obtain ⟨V, hV, hVs⟩ := ih fun W hW => h W (Set.mem_insert_of_mem _ hW)
      obtain ⟨V', hV', hV'a⟩ := key a (h a (Set.mem_insert _ _)).1 (h a (Set.mem_insert _ _)).2
      refine ⟨V ∩ V', hFi V hV V' hV', ?_⟩
      intro W hW
      have hVV : V ∩ V' ∈ G.adm := hFa (hFi V hV V' hV')
      rcases hW with rfl | hW
      · exact hTd _ hV'a _ (G.inter_mem _ _ hVV (h W (Set.mem_insert _ _)).1)
          (Set.inter_subset_inter_left _ Set.inter_subset_right)
      · exact hTd _ (hVs W hW) _ (G.inter_mem _ _ hVV (h W (Set.mem_insert_of_mem _ hW)).1)
          (Set.inter_subset_inter_left _ Set.inter_subset_left)
  refine ⟨F, ⟨hFa, ⟨U₀, hU₀F⟩, hFu, hFi, ?_⟩, ⟨U₀, hU₀S, hU₀F⟩, hFT⟩
  intro U C hU hcov
  by_contra hcon
  push_neg at hcon
  obtain ⟨V, hV, hVC⟩ := fin C (hfin U C hcov) fun W hW => ⟨G.cov_sub U C hcov hW, hcon W hW⟩
  have hUV : U ∩ V ∈ F := hFi U hU V hV
  have hc := G.cov_pullback U (U ∩ V) C hcov (hFa hUV) Set.inter_subset_left
  refine Set.disjoint_left.mp hFT hUV (hTc _ _ hc ?_)
  rintro _ ⟨W, hW, rfl⟩
  exact hTd _ (hVC W hW) _ (G.inter_mem _ _ (hFa hUV) (G.cov_sub U C hcov hW))
    (Set.inter_subset_inter_left _ Set.inter_subset_right)
