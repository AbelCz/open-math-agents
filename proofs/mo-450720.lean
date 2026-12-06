import OMAStatements.S_mo_450720
import Mathlib
open Quaternion in
theorem OMA.solution : type_of% @OMA.S_mo_450720.main := by
  have r0 : ∀ q : ℍ[ℝ], (OMA.S_mo_450720.φ q).re = q.re := fun _ => rfl
  have r1 : ∀ q : ℍ[ℝ], (OMA.S_mo_450720.φ q).imI = -q.imI := fun _ => rfl
  have r2 : ∀ q : ℍ[ℝ], (OMA.S_mo_450720.φ q).imJ = q.imJ := fun _ => rfl
  have r3 : ∀ q : ℍ[ℝ], (OMA.S_mo_450720.φ q).imK = q.imK := fun _ => rfl
  have q0 : OMA.S_mo_450720.qi.re = 0 := rfl
  have q1 : OMA.S_mo_450720.qi.imI = 1 := rfl
  have q2 : OMA.S_mo_450720.qi.imJ = 0 := rfl
  have q3 : OMA.S_mo_450720.qi.imK = 0 := rfl
  have hn : Quaternion.normSq OMA.S_mo_450720.qi = 1 := by
    rw [Quaternion.normSq_def']
    simp [q0, q1, q2, q3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q; ext <;> simp [r0, r1, r2, r3] <;> ring
  · intro r q; ext <;> simp [r0, r1, r2, r3]
  · ext <;> simp [r0, r1, r2, r3]
  · intro p q; ext <;> simp [r0, r1, r2, r3, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
  · intro q; ext <;> simp [r0, r1, r2, r3]
  · intro q; rw [Quaternion.inv_def, hn]
    ext <;> simp [r0, r1, r2, r3, q0, q1, q2, q3, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
