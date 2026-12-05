import OMAStatements.S_mo_119311

open FirstOrder FirstOrder.Language OMA.S_mo_119311

theorem OMA.solution : type_of% @OMA.S_mo_119311.main := by
  let L : FirstOrder.Language.{0, 0} := FirstOrder.Language.constantsOn Unit
  let c : L.Constants := (() : Unit)
  let φ : L.Formula Unit :=
    (Term.equal (Term.var () : L.Term Unit) (Constants.term c)).not
  refine ⟨L, φ, fun n => FirstOrder.Language.constantsOn.structure (fun _ => n + 1), ?_, ?_⟩
  · intro n k hk
    simp only [φ, Formula.realize_not, Formula.realize_equal, Term.realize_var, Term.realize_constants]
    show ¬ k = n + 1
    omega
  · rintro ⟨N, ⟨x⟩, S, h⟩
    have := h (S.funMap (L := L) c default)
    simp only [φ, Formula.realize_not, Formula.realize_equal, Term.realize_var, Term.realize_constants] at this
    exact this rfl
