import OMAStatements.S_mo_161931
import Mathlib

open OMA.S_mo_161931 in
theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q _ hq
  have hq1 : (q : ℝ) ≥ 5 := by exact_mod_cast hq
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hc : Fintype.card (ZMod q) = q := ZMod.card q
  have e1 : ∀ x : ZMod q, 2 * x + 1 = 0 ↔ x = -(2⁻¹) := by
    intro x
    constructor
    · intro h
      field_simp
      linear_combination h
    · intro h
      subst h
      field_simp
      ring
  have hb : (Finset.univ.filter (fun x : ZMod q => x ≠ 0)).card = q - 1 := by
    have : Finset.univ.filter (fun x : ZMod q => x ≠ 0) = Finset.univ \ {0} := by
      ext x; simp
    rw [this, Finset.card_sdiff_of_subset (by simp)]; simp [hc]
  have ht : ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)).card = q - 2 := by
    have : (Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0) = Finset.univ \ {0, -2} := by
      ext x; simp [add_eq_zero_iff_eq_neg]
    rw [this, Finset.card_sdiff_of_subset (by simp)]
    rw [Finset.card_pair (by intro h; apply h2; have := congrArg Neg.neg h; simpa using this.symm)]
    simp [hc]
  have hg : ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => 2 * x + 1 ≠ 0)).card = q - 2 := by
    have : (Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => 2 * x + 1 ≠ 0) = Finset.univ \ {0, -(2⁻¹)} := by
      ext x; simp [e1]
    rw [this, Finset.card_sdiff_of_subset (by simp)]
    rw [Finset.card_pair (by intro h; apply h2; simpa using h.symm)]
    simp [hc]
  have hbo : (((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)).filter (fun x => 2 * x + 1 ≠ 0)).card = q - 3 := by
    have : ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)).filter (fun x => 2 * x + 1 ≠ 0) = Finset.univ \ {0, -2, -(2⁻¹)} := by
      ext x; simp [e1, add_eq_zero_iff_eq_neg]
      tauto
    rw [this, Finset.card_sdiff_of_subset (by intro x; simp)]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · simp [hc]
    · intro h
      apply h3
      have h' := congrArg (fun y => 2 * y) h
      field_simp at h'
      linear_combination -h'
    · simp
      exact fun h => h2 (by simpa using h)
  intro base twins germain both twinFraction baseFraction
  simp only [base, twins, germain, both, twinFraction, baseFraction]
  rw [hb, ht, hg, hbo]
  have c1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have c2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have c3 : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  rw [c1, c2, c3]
  have p1 : (q : ℝ) - 1 > 0 := by linarith
  have p2 : (q : ℝ) - 2 > 0 := by linarith
  have p3 : (q : ℝ) - 3 > 0 := by linarith
  constructor
  · field_simp
    ring
  · rw [div_lt_div_iff₀ p2 p1]
    nlinarith
