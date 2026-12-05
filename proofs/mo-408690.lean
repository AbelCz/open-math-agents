import OMAStatements.S_mo_408690
import Mathlib

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial MonoidalCategory
open SSet.modelCategoryQuillen

theorem OMA.solution : type_of% @OMA.S_mo_408690.main := by
  intro n m k K _ f
  have hj : SSet.anodyneExtensions (Δ[n] ◁ Λ[m + 1, k].ι) :=
    (SSet.anodyneExtensions.horn_ι (n := m + 1) k).whiskerLeft _
  have hfib : HomotopicalAlgebra.Fibration (terminal.from K) := by
    have : SSet.KanComplex K := inferInstance
    exact this
  have hlp := hj _ hfib.mem
  have sq : CommSq f (Δ[n] ◁ Λ[m + 1, k].ι) (terminal.from K) (terminal.from _) :=
    ⟨by apply terminal.hom_ext⟩
  haveI := hlp.sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left⟩
