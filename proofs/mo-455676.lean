import OMAStatements.S_mo_455676

-- Problem: Multi-type Galton-Watson-like process where only majority-type is allowed to reproduce
-- Upstream: formal-conjectures statements/mo-455676.lean:0 (declaration OMA.S_mo_455676.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun i => child i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have e : (Finset.univ.filter (fun i => child i = false)) = Finset.univ.filter (fun i => ¬ child i = true) := by
    ext i; simp
  simp only [e]
  refine ⟨h, ?_⟩
  intro hn; omega
