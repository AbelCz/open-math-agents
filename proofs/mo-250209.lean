import OMAStatements.S_mo_250209
import Mathlib

open scoped TensorProduct

open OMA.S_mo_250209 in
theorem OMA.solution : type_of% @OMA.S_mo_250209.main := by
  intro R B S _ _ _ _ _ _ _ _ b t
  letI : Module.Free S (S ⊗[R] B) := Module.free_of_flat_of_isLocalRing
  intro bS
  rw [LinearMap.eval_charpoly]
  have h : algebraMap S (Module.End S (S ⊗[R] B)) t - Algebra.lmul S (S ⊗[R] B) bS
      = Algebra.lmul S (S ⊗[R] B) (algebraMap S (S ⊗[R] B) t - bS) := by
    rw [map_sub, AlgHom.commutes]
  rw [h, ← LinearMap.isUnit_iff_isUnit_det]
  generalize algebraMap S (S ⊗[R] B) t - bS = a
  constructor
  · rintro ⟨g, hg⟩
    have h0 := g.val_inv
    rw [hg] at h0
    have h1 := congrArg (fun f => f 1) h0
    simp at h1
    exact IsUnit.of_mul_eq_one _ h1
  · intro ha
    exact ha.map _
