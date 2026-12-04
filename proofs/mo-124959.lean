import OMAStatements.S_mo_124959
import Mathlib

open Polynomial OMA.S_mo_124959

lemma pb_even (r : pullback) (m : ℕ) (hm : 0 < m) : (2 : ℤ) ∣ (r.1.1).coeff m := by
  have h := r.2
  have h' : (Polynomial.map (Int.castRingHom (ZMod 2)) r.1.1) = C r.1.2 := h
  have := congrArg (fun p => p.coeff m) h'
  simp only [Polynomial.coeff_map, Polynomial.coeff_C, Nat.pos_iff_ne_zero.mp hm, if_false, eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this

noncomputable def chainIdeal (n : ℕ) : Ideal pullback where
  carrier := {r | (r.1.1).coeff 0 = 0 ∧ ∀ m, n < m → (4 : ℤ) ∣ (r.1.1).coeff m}
  add_mem' := by
    rintro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
    refine ⟨by simp only [Subring.coe_add, Prod.fst_add, Polynomial.coeff_add, ha0, hb0, add_zero], fun m hm => ?_⟩
    simp only [Subring.coe_add, Prod.fst_add, Polynomial.coeff_add]
    exact dvd_add (ha m hm) (hb m hm)
  zero_mem' := ⟨by simp, fun m _ => by simp⟩
  smul_mem' := by
    rintro s r ⟨hr0, hr⟩
    refine ⟨?_, fun m hm => ?_⟩
    · simp only [smul_eq_mul, Subring.coe_mul, Prod.fst_mul, Polynomial.mul_coeff_zero, hr0, mul_zero]
    · simp only [smul_eq_mul, Subring.coe_mul, Prod.fst_mul, Polynomial.coeff_mul]
      refine Finset.dvd_sum fun ij hij => ?_
      have hij : ij.1 + ij.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases hi : ij.1 = 0
      · have : ij.2 = m := by omega
        rw [this]
        exact Dvd.dvd.mul_left (hr m hm) _
      · by_cases hj : ij.2 = 0
        · rw [hj, hr0, mul_zero]; exact dvd_zero _
        · obtain ⟨u, hu⟩ := pb_even s ij.1 (Nat.pos_of_ne_zero hi)
          obtain ⟨v, hv⟩ := pb_even r ij.2 (Nat.pos_of_ne_zero hj)
          rw [hu, hv]
          exact ⟨u * v, by ring⟩

lemma chain_mono : Monotone chainIdeal := by
  intro a b hab r hr
  exact ⟨hr.1, fun m hm => hr.2 m (lt_of_le_of_lt hab hm)⟩

noncomputable def witness (n : ℕ) : pullback :=
  ⟨(C 2 * X ^ (n + 1), 0), by
    show (Polynomial.map (Int.castRingHom (ZMod 2)) (C 2 * X ^ (n + 1))) = C 0
    rw [Polynomial.map_mul, Polynomial.map_C]
    have : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
    rw [this]; simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_124959.main := by
  intro hN
  have hN' : IsNoetherian pullback pullback := hN
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr hN') ⟨chainIdeal, chain_mono⟩
  have heq : chainIdeal n = chainIdeal (n + 1) := hn (n + 1) (Nat.le_succ n)
  have hc : ∀ m, ((witness n).1.1).coeff m = if m = n + 1 then (2 : ℤ) else 0 := by
    intro m
    show (C (2 : ℤ) * X ^ (n + 1)).coeff m = _
    rw [Polynomial.coeff_C_mul_X_pow]
  have hw : witness n ∈ chainIdeal (n + 1) := by
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hc]; simp
    · rw [hc, if_neg (by omega)]; exact dvd_zero _
  rw [← heq] at hw
  have h4 := hw.2 (n + 1) (Nat.lt_succ_self n)
  rw [hc, if_pos rfl] at h4
  omega
