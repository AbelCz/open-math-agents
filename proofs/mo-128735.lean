import OMAStatements.S_mo_128735
import Mathlib

open OMA.S_mo_128735

set_option maxHeartbeats 1600000 in
lemma son18_cx (k : Type u_1) [CommRing k] (a b c : k) :
    g k a b c * x k - x k * g k a b c =
    (-b^3) • (x k * x k * r1 k a b c) +
    (-a*c^2) • (y k * z k * r1 k a b c) +
    (b^3) • (x k * r1 k a b c * x k) +
    (a*c^2) • (r1 k a b c * y k * z k) +
    (-c^3) • (x k * y k * r2 k a b c) +
    (-a^2*b) • (y k * x k * r2 k a b c) +
    (b^3) • (x k * r2 k a b c * y k) +
    (c^3) • (y k * r2 k a b c * x k) +
    (-a*b*c) • (z k * r2 k a b c * z k) +
    (b^2*c) • (r2 k a b c * z k * z k) +
    (-b^3) • (x k * z k * r3 k a b c) +
    (-b^2*c) • (y k * y k * r3 k a b c) +
    (a*b*c) • (y k * r3 k a b c * y k) +
    (a^2*b) • (r3 k a b c * x k * z k) := by
  simp only [g, r1, r2, r3, mul_add, add_mul, mul_sub, sub_mul, smul_add, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_assoc, smul_sub]
  module

set_option maxHeartbeats 1600000 in
lemma son18_cy (k : Type u_1) [CommRing k] (a b c : k) :
    g k a b c * y k - y k * g k a b c =
    (-b^3 + c^3) • (y k * x k * r1 k a b c) +
    (-b^2*c) • (z k * z k * r1 k a b c) +
    (b^3 - c^3) • (x k * r1 k a b c * y k) +
    (-a^3) • (y k * r1 k a b c * x k) +
    (a*b*c) • (z k * r1 k a b c * z k) +
    (-b^3) • (r1 k a b c * x k * y k) +
    (-a^2*c) • (r1 k a b c * z k * z k) +
    (b*c^2) • (x k * z k * r2 k a b c) +
    (a^3) • (y k * y k * r2 k a b c) +
    (-a^3 + b^3) • (y k * r2 k a b c * y k) +
    (-b*c^2) • (r2 k a b c * x k * z k) +
    (-b^3) • (r2 k a b c * y k * y k) +
    (a^2*c) • (x k * x k * r3 k a b c) +
    (a^3) • (y k * z k * r3 k a b c) +
    (-a*b*c) • (x k * r3 k a b c * x k) +
    (b^3) • (z k * r3 k a b c * y k) +
    (b^2*c) • (r3 k a b c * x k * x k) := by
  simp only [g, r1, r2, r3, mul_add, add_mul, mul_sub, sub_mul, smul_add, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_assoc, smul_sub]
  module

set_option maxHeartbeats 1600000 in
lemma son18_cz (k : Type u_1) [CommRing k] (a b c : k) :
    g k a b c * z k - z k * g k a b c =
    (a^2*c) • (y k * y k * r1 k a b c) +
    (c^3) • (z k * x k * r1 k a b c) +
    (b^3) • (x k * r1 k a b c * z k) +
    (-a*b*c) • (y k * r1 k a b c * y k) +
    (a^3 - c^3) • (r1 k a b c * x k * z k) +
    (b^2*c) • (r1 k a b c * y k * y k) +
    (-b^2*c) • (x k * x k * r2 k a b c) +
    (a*b*c) • (x k * r2 k a b c * x k) +
    (-a^3 + c^3) • (y k * r2 k a b c * z k) +
    (-c^3) • (z k * r2 k a b c * y k) +
    (-a^2*c) • (r2 k a b c * x k * x k) +
    (-b^3) • (r2 k a b c * y k * z k) +
    (-a*c^2) • (x k * y k * r3 k a b c) +
    (a*c^2) • (r3 k a b c * x k * y k) := by
  simp only [g, r1, r2, r3, mul_add, add_mul, mul_sub, sub_mul, smul_add, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_assoc, smul_sub]
  module


theorem OMA.solution : type_of% @OMA.S_mo_128735.main := by
  intro k _ a b c
  have hr1 : RingQuot.mkAlgHom k (Rel k a b c) (r1 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k (Rel.rel1 : Rel k a b c _ _), map_zero]
  have hr2 : RingQuot.mkAlgHom k (Rel k a b c) (r2 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k (Rel.rel2 : Rel k a b c _ _), map_zero]
  have hr3 : RingQuot.mkAlgHom k (Rel k a b c) (r3 k a b c) = 0 := by
    rw [RingQuot.mkAlgHom_rel k (Rel.rel3 : Rel k a b c _ _), map_zero]
  have hgen : ∀ i : Fin 3, RingQuot.mkAlgHom k (Rel k a b c) (FreeAlgebra.ι k i) *
      RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) =
      RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) *
      RingQuot.mkAlgHom k (Rel k a b c) (FreeAlgebra.ι k i) := by
    intro i
    fin_cases i
    · have h := congrArg (RingQuot.mkAlgHom k (Rel k a b c)) (son18_cx k a b c)
      simp [hr1, hr2, hr3] at h
      exact (sub_eq_zero.mp h).symm
    · have h := congrArg (RingQuot.mkAlgHom k (Rel k a b c)) (son18_cy k a b c)
      simp [hr1, hr2, hr3] at h
      exact (sub_eq_zero.mp h).symm
    · have h := congrArg (RingQuot.mkAlgHom k (Rel k a b c)) (son18_cz k a b c)
      simp [hr1, hr2, hr3] at h
      exact (sub_eq_zero.mp h).symm
  rw [Subalgebra.mem_center_iff]
  intro w
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k a b c) w
  induction f using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.commutes]
  | grade1 i => exact hgen i
  | mul p q hp hq => rw [map_mul, mul_assoc, hq, ← mul_assoc, hp, mul_assoc]
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
