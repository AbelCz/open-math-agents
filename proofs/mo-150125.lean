import OMAStatements.S_mo_150125
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  refine ⟨contDiff_const_smul _, contDiff_const_smul _, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [norm_smul, Real.norm_ofNat]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  · intro x
    rw [smul_smul]; norm_num
  · intro x
    rw [smul_smul]; norm_num
  · intro x
    exact map_smul O _ _
