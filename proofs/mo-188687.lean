import OMAStatements.S_mo_188687

theorem OMA.solution : type_of% @OMA.S_mo_188687.main := by
  intro A B C D _ _ _ _ Gₗ G Fₗ F K H adjG adjF _ _ _ _ θ b
  have : CategoryTheory.IsIso (adjG.unit.app b) := inferInstance
  have : CategoryTheory.IsIso (adjF.counit.app (K.obj (Gₗ.obj b))) := inferInstance
  have : CategoryTheory.IsIso (θ.hom.app (Gₗ.obj b)) := inferInstance
  infer_instance
