import OMAStatements.S_mo_124959
import Mathlib

open OMA.S_mo_124959 Polynomial

namespace F2PB

lemma mem_even (r : pullback) (i : ℕ) (hi : i ≠ 0) : (2 : ℤ) ∣ r.1.1.coeff i := by
  have h' : Polynomial.map (Int.castRingHom (ZMod 2)) r.1.1 = Polynomial.C r.1.2 := r.2
  have h2 := congrArg (fun q => q.coeff i) h'
  simp only [Polynomial.coeff_map, Polynomial.coeff_C, if_neg hi] at h2
  have h3 : ((r.1.1.coeff i : ℤ) : ZMod 2) = 0 := h2
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h3
  exact_mod_cast this

noncomputable def I (n : ℕ) : Ideal pullback where
  carrier := {r | r.1.1.coeff 0 = 0 ∧ ∀ m, n < m → (4 : ℤ) ∣ r.1.1.coeff m}
  add_mem' := by
    rintro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
    refine ⟨?_, fun m hm => ?_⟩
    · simp [ha0, hb0]
    · simpa using dvd_add (ha m hm) (hb m hm)
  zero_mem' := by
    refine ⟨by simp, fun m _ => by simp⟩
  smul_mem' := by
    rintro c x ⟨hx0, hx⟩
    refine ⟨?_, fun m hm => ?_⟩
    · simp [Polynomial.mul_coeff_zero, hx0]
    · have : (c • x).1.1 = c.1.1 * x.1.1 := rfl
      rw [this, Polynomial.coeff_mul]
      apply Finset.dvd_sum
      rintro ⟨i, j⟩ hij
      have hsum : i + j = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases hi : i = 0
      · subst hi
        have : j = m := by omega
        subst this
        exact Dvd.dvd.mul_left (hx j hm) _
      · by_cases hj : j = 0
        · subst hj
          simp [hx0]
        · have h1 := mem_even c i hi
          have h2 := mem_even x j hj
          have : (2 : ℤ) * 2 ∣ c.1.1.coeff i * x.1.1.coeff j := mul_dvd_mul h1 h2
          exact this

lemma I_mono : Monotone I := by
  intro a b hab r hr
  exact ⟨hr.1, fun m hm => hr.2 m (by omega)⟩

noncomputable def elt (n : ℕ) : pullback :=
  ⟨(Polynomial.C 2 * Polynomial.X ^ (n + 1), 0), by
    change Polynomial.map (Int.castRingHom (ZMod 2)) (Polynomial.C 2 * Polynomial.X ^ (n + 1))
      = Polynomial.C (0 : ZMod 2)
    have h2 : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
    rw [Polynomial.map_mul, Polynomial.map_C, h2]
    simp⟩

lemma elt_coeff (n m : ℕ) : (elt n).1.1.coeff m = if m = n + 1 then 2 else 0 := by
  change (Polynomial.C (2 : ℤ) * Polynomial.X ^ (n + 1)).coeff m = _
  rw [Polynomial.coeff_C_mul_X_pow]

end F2PB

theorem OMA.solution : type_of% @OMA.S_mo_124959.main := by
  intro hN
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr hN) ⟨F2PB.I, F2PB.I_mono⟩
  have h := hn (n + 1) (by omega)
  have h1 : F2PB.elt n ∈ F2PB.I (n + 1) := by
    refine ⟨?_, fun m hm => ?_⟩
    · rw [F2PB.elt_coeff]; simp
    · rw [F2PB.elt_coeff, if_neg (by omega)]; simp
  have h2 : F2PB.elt n ∈ F2PB.I n := by
    have : F2PB.I n = F2PB.I (n + 1) := h
    rw [this]; exact h1
  have h3 := h2.2 (n + 1) (by omega)
  rw [F2PB.elt_coeff, if_pos rfl] at h3
  omega
