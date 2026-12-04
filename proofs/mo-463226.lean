import OMAStatements.S_mo_463226
import Mathlib

namespace Fab3
open OMA.S_mo_463226

/-- Automorphisms preserving the subgroup `G × 1` exactly. -/
def stab (G H : Type) [Group G] [Group H] : Subgroup (MulAut (G × H)) where
  carrier := {φ | ∀ x, (φ x).2 = 1 ↔ x.2 = 1}
  one_mem' := fun x => Iff.rfl
  mul_mem' := fun {a b} ha hb x => by
    rw [MulAut.mul_apply, ha, hb]
  inv_mem' := fun {a} ha x => by
    have := ha (a⁻¹ x)
    rw [MulAut.apply_inv_self] at this
    exact this.symm

theorem inn_le (G H : Type) [Group G] [CommGroup H] : Inn (G × H) ≤ stab G H := by
  have hN : ((MulAut.conj : (G × H) →* MulAut (G × H)).range).Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨x, rfl⟩ := hn
    refine ⟨g x, ?_⟩
    ext y <;> simp [MulAut.conj_apply]
  have h1 : Inn (G × H) ≤ (MulAut.conj : (G × H) →* MulAut (G × H)).range := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  intro φ hφ
  obtain ⟨x, rfl⟩ := h1 hφ
  intro y
  show (x * y * x⁻¹).2 = 1 ↔ y.2 = 1
  simp

theorem range_le (G H : Type) [Group G] [Group H] : (prodAut G H).range ≤ stab G H := by
  rintro _ ⟨p, rfl⟩ x
  show (p.2 x.2) = 1 ↔ x.2 = 1
  simp

def shear {G H : Type} [Group G] [CommGroup H] (ψ : G →* H) : MulAut (G × H) where
  toFun x := (x.1, x.2 * ψ x.1)
  invFun x := (x.1, x.2 * (ψ x.1)⁻¹)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    ext
    · simp
    · simp only [Prod.snd_mul, Prod.fst_mul, map_mul]
      exact mul_mul_mul_comm _ _ _ _

theorem shear_pow {G H : Type} [Group G] [CommGroup H] (ψ : G →* H) (n : ℕ) (x : G × H) :
    ((shear ψ) ^ n) x = (x.1, x.2 * ψ x.1 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    show ((x.1, x.2 * ψ x.1 ^ n).1, (x.1, x.2 * ψ x.1 ^ n).2 * ψ (x.1, x.2 * ψ x.1 ^ n).1) = _
    simp [pow_succ, mul_assoc]

end Fab3

open Fab3 OMA.S_mo_463226 in
theorem OMA.solution : type_of% @OMA.S_mo_463226.main := by
  intro k a hk ha hfin
  let G := FreeGroup (Fin k)
  let H := Multiplicative (Fin a → ℤ)
  let ψ : G →* H := FreeGroup.lift (fun _ => Multiplicative.ofAdd (fun _ => (1 : ℤ)))
  have hidx : (outProd G H).index ≠ 0 := hfin.index_ne_zero
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx
    (QuotientGroup.mk' (Inn (G × H)) (shear ψ))
  obtain ⟨p, hp, hpe⟩ := hmem
  have hpe' : (QuotientGroup.mk p : Out (G × H)) = QuotientGroup.mk ((shear ψ) ^ n) := hpe
  rw [QuotientGroup.eq] at hpe'
  have h1 : p⁻¹ * (shear ψ) ^ n ∈ stab G H := inn_le G H hpe'
  have h2 : p ∈ stab G H := range_le G H hp
  have h3 : (shear ψ) ^ n ∈ stab G H := by
    have := (stab G H).mul_mem h2 h1
    simpa using this
  have h4 := (h3 ((FreeGroup.of ⟨0, hk⟩ : G), (1 : H))).2 rfl
  rw [shear_pow] at h4
  have h5 : ψ (FreeGroup.of ⟨0, hk⟩) ^ n = 1 := by simpa using h4
  have h6 : ψ (FreeGroup.of ⟨0, hk⟩) = Multiplicative.ofAdd (fun _ => (1 : ℤ)) := by
    exact FreeGroup.lift_apply_of
  rw [h6, ← ofAdd_nsmul] at h5
  have h7 : (n • (fun _ : Fin a => (1 : ℤ))) = 0 := h5
  have h8 := congrFun h7 ⟨0, ha⟩
  simp at h8
  omega
