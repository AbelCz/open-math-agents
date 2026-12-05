import OMAStatements.S_mo_463226
import Mathlib

open OMA.S_mo_463226

namespace Son463226

variable (X : Type) [Group X]

lemma inn_le : Inn X ≤ (MulAut.conj : X →* MulAut X).range := by
  haveI : ((MulAut.conj : X →* MulAut X).range).Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨c, rfl⟩ := hn
    refine ⟨g c, ?_⟩
    ext x
    simp [MulAut.conj_apply]
  exact Subgroup.normalClosure_le_normal (by rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩)


variable (k a : ℕ)

noncomputable def psi : FreeGroup (Fin k) →* Multiplicative (Fin a → ℤ) :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (fun _ : Fin a => (1 : ℤ)))

noncomputable def shear : MulAut (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) where
  toFun p := (p.1, p.2 * psi k a p.1)
  invFun p := (p.1, p.2 * (psi k a p.1)⁻¹)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p q := by
    refine Prod.ext rfl ?_
    show (p.2 * q.2) * psi k a (p.1 * q.1) = (p.2 * psi k a p.1) * (q.2 * psi k a q.1)
    rw [map_mul]
    exact mul_mul_mul_comm _ _ _ _

lemma shear_pow (n : ℕ) (p : FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) :
    (shear k a ^ n) p = (p.1, p.2 * psi k a p.1 ^ n) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MulAut.mul_apply, show (shear k a) p = (p.1, p.2 * psi k a p.1) from rfl, ih]
    simp [pow_succ, mul_assoc, mul_comm]

end Son463226

theorem OMA.solution : type_of% @OMA.S_mo_463226.main := by
  intro k a hk ha hfin
  have hx := Subgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero
    (QuotientGroup.mk (Son463226.shear k a) : Out (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)))
  obtain ⟨n, hn0, -, hn⟩ := hx
  rw [← QuotientGroup.mk_pow] at hn
  obtain ⟨q, ⟨pr, rfl⟩, hq⟩ := Subgroup.mem_map.1 hn
  obtain ⟨c, hc⟩ := Son463226.inn_le _ (QuotientGroup.eq.1 hq)
  have h2 : Son463226.shear k a ^ n =
      prodAut (FreeGroup (Fin k)) (Multiplicative (Fin a → ℤ)) pr * MulAut.conj c := by
    rw [hc, mul_inv_cancel_left]
  let x0 : FreeGroup (Fin k) := FreeGroup.of ⟨0, hk⟩
  have h3 := congrArg (fun f : MulAut (FreeGroup (Fin k) × Multiplicative (Fin a → ℤ)) =>
    (f (x0, 1)).2) h2
  simp only [Son463226.shear_pow, MulAut.mul_apply] at h3
  have h4 : (MulAut.conj c (x0, (1 : Multiplicative (Fin a → ℤ)))).2 = 1 := by
    simp [MulAut.conj_apply]
  have h5 : (prodAut (FreeGroup (Fin k)) (Multiplicative (Fin a → ℤ)) pr
      (MulAut.conj c (x0, (1 : Multiplicative (Fin a → ℤ))))).2 = 1 := by
    change pr.2 (MulAut.conj c (x0, (1 : Multiplicative (Fin a → ℤ)))).2 = 1
    rw [h4, map_one]
  rw [h5] at h3
  have h6 : Son463226.psi k a x0 = Multiplicative.ofAdd (fun _ : Fin a => (1 : ℤ)) := by
    simp [Son463226.psi, x0]
  rw [h6, one_mul] at h3
  have h7 := congrArg (fun z : Multiplicative (Fin a → ℤ) => (Multiplicative.toAdd z) ⟨0, ha⟩) h3
  simp at h7
  omega
