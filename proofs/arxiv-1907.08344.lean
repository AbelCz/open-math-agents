import OMAStatements.S_arxiv_1907_08344

theorem Fab4AE.len {R : Type*} [CommRing R] (I J : Ideal R) :
    Module.length R (R ⧸ (I ⊓ J)) ≤ Module.length R (R ⧸ I) + Module.length R (R ⧸ J) := by
  rw [← Module.length_prod]
  have hk : LinearMap.ker ((Submodule.mkQ I).prod (Submodule.mkQ J)) = I ⊓ J := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  exact Module.length_le_of_injective
    (Submodule.liftQ (I ⊓ J) ((Submodule.mkQ I).prod (Submodule.mkQ J)) hk.ge)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hk.le))

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := by
  intro R _ _ _ I _ N
  exact Fab4AE.len I _
