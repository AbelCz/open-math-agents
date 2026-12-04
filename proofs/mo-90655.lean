import OMAStatements.S_mo_90655
import Mathlib

open CategoryTheory Rep in
theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  intro k H _ _ _ S
  classical
  refine ⟨⟨indResAdjunction k S.subtype⟩, ⟨resIndAdjunction k S⟩, ⟨indCoindNatIso k S⟩,
    fun A hA => ?_⟩
  have hc : FiniteDimensional k (coind S.subtype A).V :=
    inferInstanceAs (FiniteDimensional k (Representation.coindV S.subtype A.ρ))
  refine ⟨?_, hc⟩
  have hinj : Function.Injective (indToCoind A) := by
    intro x y hxy
    have h := indToCoind_coindToInd A
    have hx := congrArg (fun F => F x) h
    have hy := congrArg (fun F => F y) h
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  exact FiniteDimensional.of_injective (indToCoind A) hinj
