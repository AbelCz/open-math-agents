import OMAStatements.S_mo_25494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_25494.main := by
  intro a b u du f hu hdu hf ha hb
  refine ⟨?_, fun c x => (hu x).add_const c⟩
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -du x) (f' := f) (a := a) (b := b)
    (fun x _ => by have := (hdu x).neg; rwa [neg_neg] at this) hf
  rw [this]; simp [ha, hb]
