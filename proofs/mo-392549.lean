import OMAStatements.S_mo_392549

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392549.main) := by
  intro h
  let w : (∅ : Scheme.{0}) ⟶ Spec (.of ℚ) := Scheme.emptyTo _
  have hE : IsEmpty ((∅ : Scheme.{0}) : Type) := inferInstanceAs (IsEmpty PEmpty)
  have key := h (∅ : Scheme.{0}) w inferInstance inferInstance inferInstance inferInstance
    (fun K _ _ _ _ _ => by
      have : Subsingleton ((∅ : Scheme.{0}) : Type) := inferInstance
      simp [Dense, closure_empty])
  obtain ⟨f, _⟩ := key
  exact hE.false (f (IsLocalRing.closedPoint ℚ)) 
