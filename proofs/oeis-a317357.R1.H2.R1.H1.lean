import OMAReductions.R_oeis_a317357_R1_H2_R1

/-!
# The discrepancy as a function of the exponent

Giuga's local criterion is described in Borwein, Borwein, Borwein and Girgensohn,
*Giuga's conjecture on primality*. The finite-field sum below uses Mathlib's
`FiniteField.sum_pow_units`. The block argument also occurs in the merged Agoh–Giuga reductions.
-/
open Finset

private theorem blocks (p e q : ℕ) :
    ∑ i ∈ range (q * p), (i : ZMod p) ^ e = (q : ZMod p) * ∑ i ∈ range p, (i : ZMod p) ^ e := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp [Nat.cast_add, Nat.cast_mul, add_mul]

private theorem one_block (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    ∑ i ∈ range p, (i : ZMod p) ^ e = if p - 1 ∣ e then -1 else 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hr : range p = insert 0 (Ico 1 p) := by
    ext i
    simp only [mem_range, mem_insert, mem_Ico]
    have := hp.pos
    omega
  rw [hr, sum_insert (by simp), Nat.cast_zero, zero_pow he.ne', zero_add]
  have units : (∑ v ∈ Ico 1 p, (v : ZMod p) ^ e) = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e :=
    Finset.sum_bij'
      (fun v hv => Units.mk0 (v : ZMod p) (mt (ZMod.natCast_eq_zero_iff v p).mp
        (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hv).1 (mem_Ico.mp hv).2)))
      (fun u _ => (u : ZMod p).val)
      (fun _ _ => mem_univ _)
      (fun u _ => by grind [u.ne_zero, ZMod.val_ne_zero, ZMod.val_lt])
      (fun v hv => by simp [ZMod.val_cast_of_lt (mem_Ico.mp hv).2])
      (fun u _ => Units.ext (ZMod.natCast_zmod_val _))
      (fun _ _ => rfl)
  rw [units, FiniteField.sum_pow_units, ZMod.card]

private theorem local_criterion : OMA.R_oeis_a317357_R1_H2_R1.H1 := by
  intro m e p he hp pm
  let _ : Fact p.Prime := ⟨hp⟩
  have sum : ∑ i ∈ range m, (i : ZMod p) ^ e =
      ((m / p : ℕ) : ZMod p) * (if p - 1 ∣ e then -1 else 0) := by
    have h := blocks p e (m / p)
    rwa [Nat.div_mul_cancel pm, one_block p e hp he] at h
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  simp only [Nat.cast_pow, sum]
  by_cases divides : p - 1 ∣ e
  · rw [if_pos divides, and_iff_right divides, mul_neg_one, ← sub_eq_add_neg, sub_eq_zero]
    simpa [eq_comm] using (ZMod.natCast_eq_natCast_iff (m / p) 1 p)
  · simp [divides]

namespace OMA.A317357

end OMA.A317357

theorem OMA.solution : OMA.R_oeis_a317357_R1_H2_R1.H1 := local_criterion
