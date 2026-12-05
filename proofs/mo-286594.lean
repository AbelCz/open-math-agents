import OMAStatements.S_mo_286594

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  classical
  by_contra hne
  have hdisj : Disjoint s (s.image (fun a => aᶜ)) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc'
    exact hne ⟨a, ha, aᶜ, hc, fun i => by simp⟩
  have hcard : (s.image (fun a => aᶜ)).card = s.card :=
    Finset.card_image_of_injective _ compl_injective
  have := Finset.card_le_univ (s ∪ s.image (fun a => aᶜ))
  rw [Finset.card_union_of_disjoint hdisj, hcard] at this
  simp [Fintype.card_finset] at this
  omega
