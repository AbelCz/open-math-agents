import OMAStatements.S_mo_456216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  unfold OMA.S_mo_456216.iterateDist
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · congr 1
    ext1 <;> simp only [edist_comm] <;> rfl
  · refine iSup_le fun x => iSup_le fun n => ?_
    calc edist ((f^[n]) x) ((h^[n]) x)
        ≤ edist ((f^[n]) x) ((g^[n]) x) + edist ((g^[n]) x) ((h^[n]) x) := edist_triangle _ _ _
      _ ≤ _ := add_le_add (le_iSup₂ (f := fun x n => edist ((f^[n]) x) ((g^[n]) x)) x n)
            (le_iSup₂ (f := fun x n => edist ((g^[n]) x) ((h^[n]) x)) x n)
  · constructor
    · intro hz
      funext x
      have := le_iSup₂ (f := fun x n => edist ((f^[n]) x) ((g^[n]) x)) x 1
      simp only [hz, nonpos_iff_eq_zero, Function.iterate_one, edist_eq_zero] at this
      exact this
    · rintro rfl
      simp
