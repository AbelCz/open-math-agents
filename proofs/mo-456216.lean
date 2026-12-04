import OMAStatements.S_mo_456216
import Mathlib

open scoped ENNReal in
open OMA.S_mo_456216 in
theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [iterateDist]
  · simp only [iterateDist, edist_comm]
  · unfold iterateDist
    refine iSup_le fun x => iSup_le fun n => ?_
    calc edist (f^[n] x) (h^[n] x) ≤ edist (f^[n] x) (g^[n] x) + edist (g^[n] x) (h^[n] x) :=
          edist_triangle _ _ _
      _ ≤ _ := add_le_add
          (le_iSup₂ (f := fun x n => edist (f^[n] x) (g^[n] x)) x n)
          (le_iSup₂ (f := fun x n => edist (g^[n] x) (h^[n] x)) x n)
  · constructor
    · intro h0
      funext x
      have h1 : edist (f^[1] x) (g^[1] x) ≤ iterateDist f g :=
        le_iSup₂ (f := fun x n => edist (f^[n] x) (g^[n] x)) x 1
      rw [h0] at h1
      simpa using h1
    · rintro rfl
      simp [iterateDist]
