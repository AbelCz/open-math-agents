import OMAStatements.S_mo_429191

open CategoryTheory in
theorem OMA.aux.{v, u} (C : Type u) [Category.{v} C] [Small.{v} C] (X : C) :
    Small.{v} (Sieve X) := by
  let f : Sieve X → Set (Σ Y : C, (Y ⟶ X)) := fun S => {p | S.arrows p.2}
  haveI : Small.{v} (Set (Σ Y : C, (Y ⟶ X))) := inferInstance
  refine small_of_injective (f := f) ?_
  intro S T h
  ext Y g
  exact Set.ext_iff.mp h ⟨Y, g⟩

theorem OMA.solution : type_of% @OMA.S_mo_429191.main :=
  fun C _ _ X => OMA.aux C X
