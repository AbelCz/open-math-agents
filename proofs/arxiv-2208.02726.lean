import OMAStatements.S_arxiv_2208_02726

-- Problem: Algebraic Experimental Design: Theory and Computation
-- Upstream: formal-conjectures statements/arxiv-2208.02726.lean:0 (declaration OMA.S_arxiv_2208_02726.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02726.main := by
  intro p _ n V hV hdiag
  classical
  obtain ⟨a, haV, ha⟩ := hdiag
  obtain ⟨b, hbV, hba⟩ := Finset.exists_mem_ne (by omega : 1 < V.card) a
  have hexmin : ∀ (P : Finset (Fin n) → Prop) (S0 : Finset (Fin n)), P S0 →
      ∃ S ⊆ S0, P S ∧ ∀ S' ⊂ S, ¬ P S' := by
    intro P S0 h0
    obtain ⟨m, hm, hmin⟩ := exists_minimal_le_of_wellFoundedLT P S0 h0
    refine ⟨m, hm, hmin.1, fun S' hS' hP => ?_⟩
    exact absurd (hmin.2 hP hS'.le) (not_le_of_gt hS')
  refine ⟨fun x => if x = a then 1 else 0, ?_⟩
  have hfits_univ : OMA.S_arxiv_2208_02726.Fits V (fun x => if x = a then (1 : ZMod p) else 0) Finset.univ := by
    refine ⟨fun x => if x = a then 1 else 0, fun x y hxy => ?_, fun v _ => rfl⟩
    have : x = y := funext fun i => hxy i (Finset.mem_univ i)
    rw [this]
  have hnot_empty : ¬ OMA.S_arxiv_2208_02726.Fits V (fun x => if x = a then (1 : ZMod p) else 0) ∅ := by
    rintro ⟨f, hf, hfv⟩
    have h1 := hfv a haV
    have h2 := hfv b hbV
    have h3 := hf a b (by simp)
    simp [hba] at h1 h2
    rw [h1, h2] at h3
    exact one_ne_zero h3
  obtain ⟨S1, hS1sub, hS1fit, hS1min⟩ := hexmin _ _ hfits_univ
  have hS1ne : S1.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    exact hnot_empty hS1fit
  obtain ⟨i, hi⟩ := hS1ne
  have hfits_erase : OMA.S_arxiv_2208_02726.Fits V (fun x => if x = a then (1 : ZMod p) else 0) (Finset.univ.erase i) := by
    refine ⟨fun x => if (∀ j, j ≠ i → x j = a j) then 1 else 0, fun x y hxy => ?_, fun v hv => ?_⟩
    · have : (∀ j, j ≠ i → x j = a j) ↔ (∀ j, j ≠ i → y j = a j) := by
        constructor
        · intro h j hj; rw [← hxy j (by simp [hj])]; exact h j hj
        · intro h j hj; rw [hxy j (by simp [hj])]; exact h j hj
      simp only [this]
    · by_cases hva : v = a
      · subst hva; simp
      · have h2 := ha v hv hva
        obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < (Finset.univ.filter (fun i => a i ≠ v i)).card) i
        have hjv : a j ≠ v j := (Finset.mem_filter.1 hj).2
        have : ¬ (∀ j, j ≠ i → v j = a j) := fun h => hjv (h j hji).symm
        simp [this, hva]
  obtain ⟨S2, hS2sub, hS2fit, hS2min⟩ := hexmin _ _ hfits_erase
  refine ⟨S1, S2, ?_, ⟨hS1fit, hS1min⟩, ⟨hS2fit, hS2min⟩⟩
  intro h
  have : i ∈ S2 := h ▸ hi
  have := hS2sub this
  simp at this


