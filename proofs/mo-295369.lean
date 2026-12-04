import OMAStatements.S_mo_295369
import Mathlib

universe u

theorem OMA.aux (X : Type u) [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] : BaireSpace C(X, Bool) := by
  have h1 : CompleteSpace C(X, Bool) := inferInstance
  have h0 : (uniformity Bool).IsCountablyGenerated := by
    rw [show uniformity Bool = _ from bot_uniformity]
    infer_instance
  have h2 : (uniformity C(X, Bool)).IsCountablyGenerated := inferInstance
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_295369.main := by
  intro X _ _ _
  exact OMA.aux X
