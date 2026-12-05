import OMAStatements.S_mo_85628

-- Problem: Characterizing the image of a faithful left adjoint.
-- Upstream: formal-conjectures statements/mo-85628.lean:0 (declaration OMA.S_mo_85628.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open CategoryTheory OMA.S_mo_85628

lemma son44_dis : ¬ (∀ (C D : Type) [SmallCategory C] [SmallCategory D] (L : C ⥤ D) (R : D ⥤ C)
    (adj : L ⊣ R), L.Faithful → R.IsLeftAdjoint →
    ∀ d : D, Epi (adj.counit.app d) → L.essImage d) := by
  intro h
  let L : Discrete PUnit.{1} ⥤ Fin 2 := (Functor.const _).obj 0
  let R : Fin 2 ⥤ Discrete PUnit.{1} := (Functor.const _).obj ⟨⟨⟩⟩
  let adj : L ⊣ R := Adjunction.mkOfHomEquiv
    { homEquiv := fun c d =>
        { toFun := fun _ => 𝟙 _
          invFun := fun _ => homOfLE (Fin.zero_le _)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  have hL : L.Faithful := ⟨fun {X Y f g} _ => Subsingleton.elim _ _⟩
  let adj2 : R ⊣ (Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2) := Adjunction.mkOfHomEquiv
    { homEquiv := fun c d =>
        { toFun := fun _ => homOfLE (Fin.le_last _)
          invFun := fun _ => 𝟙 _
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  have hR : R.IsLeftAdjoint := adj2.isLeftAdjoint
  have hmain := h (Discrete PUnit.{1}) (Fin 2) L R adj hL hR (1 : Fin 2)
    ⟨fun {Z} g k _ => by
      apply Subsingleton.elim⟩
  obtain ⟨Y, ⟨e⟩⟩ := hmain
  have h1 : (1 : Fin 2) ≤ 0 := leOfHom e.inv
  exact absurd h1 (by decide)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := son44_dis
