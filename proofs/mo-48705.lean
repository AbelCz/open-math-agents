import OMAStatements.S_mo_48705
import Mathlib

open Polynomial

theorem son18_irr : Irreducible (X ^ 6 + C 2 : (ZMod 7)[X]) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set f : (ZMod 7)[X] := X ^ 6 + C 2 with hf
  have hmonic : f.Monic := by
    rw [hf]; exact monic_X_pow_add_C _ (by norm_num)
  have hdeg : f.natDegree = 6 := by
    rw [hf]; exact natDegree_X_pow_add_C
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod 7)) f (by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]; norm_num)
  have hchar : (7 : AlgebraicClosure (ZMod 7)) = 0 := by
    have := CharP.cast_eq_zero (AlgebraicClosure (ZMod 7)) 7
    exact_mod_cast this
  have h6 : α ^ 6 = -2 := by
    have : α ^ 6 + 2 = 0 := by simpa [hf, map_ofNat] using hα
    linear_combination this
  have h36 : α ^ 36 = 1 := by
    have : α ^ 36 = (α ^ 6) ^ 6 := by ring
    rw [this, h6]
    linear_combination (9 * (7:AlgebraicClosure (ZMod 7)) ^ 0 * 0 + 1 * 9) * hchar
  have hone : (1 : AlgebraicClosure (ZMod 7)) ≠ 0 := one_ne_zero
  have h18 : α ^ 18 ≠ 1 := by
    intro h
    have e : α ^ 18 = (α ^ 6) ^ 3 := by ring
    rw [e, h6] at h
    apply hone
    linear_combination (-4) * h + (-5 + 4 * 0) * hchar
  have h12 : α ^ 12 ≠ 1 := by
    intro h
    have e : α ^ 12 = (α ^ 6) ^ 2 := by ring
    rw [e, h6] at h
    apply hone
    linear_combination (-2) * h + hchar
  have hint : IsIntegral (ZMod 7) α := Algebra.IsIntegral.isIntegral α
  have hα0 : α ≠ 0 := by
    intro h
    rw [h] at h6
    apply hone
    have : (2 : AlgebraicClosure (ZMod 7)) = 0 := by linear_combination h6
    linear_combination hchar - 3 * this
  have hord : orderOf α = 36 := by
    have h1 : orderOf α ∣ 36 := orderOf_dvd_of_pow_eq_one h36
    have h2 : ¬ orderOf α ∣ 18 := fun h => h18 (orderOf_dvd_iff_pow_eq_one.mp h)
    have h3 : ¬ orderOf α ∣ 12 := fun h => h12 (orderOf_dvd_iff_pow_eq_one.mp h)
    have h4 := Nat.le_of_dvd (by norm_num) h1
    generalize orderOf α = o at *
    interval_cases o <;> omega
  haveI : FiniteDimensional (ZMod 7) (IntermediateField.adjoin (ZMod 7) {α}) :=
    IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod 7) {α}) := Module.finite_of_finite (ZMod 7)
  haveI : Fintype (IntermediateField.adjoin (ZMod 7) {α}) := Fintype.ofFinite _
  have hd := IntermediateField.adjoin.finrank hint
  have hcard : Fintype.card (IntermediateField.adjoin (ZMod 7) {α}) = 7 ^ (minpoly (ZMod 7) α).natDegree := by
    rw [← hd, @Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card]
  have hfermat : α ^ (7 ^ (minpoly (ZMod 7) α).natDegree - 1) = 1 := by
    have g0 : (IntermediateField.AdjoinSimple.gen (ZMod 7) α) ≠ 0 := by
      intro h
      apply hα0
      have := congrArg (fun x : IntermediateField.adjoin (ZMod 7) {α} => (x : AlgebraicClosure (ZMod 7))) h
      simpa using this
    have := FiniteField.pow_card_sub_one_eq_one _ g0
    rw [hcard] at this
    have := congrArg (fun x : IntermediateField.adjoin (ZMod 7) {α} => (x : AlgebraicClosure (ZMod 7))) this
    simpa using this
  have hdvd : 36 ∣ 7 ^ (minpoly (ZMod 7) α).natDegree - 1 := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one hfermat
  have hmd : minpoly (ZMod 7) α ∣ f := minpoly.dvd (ZMod 7) α hα
  have hle : (minpoly (ZMod 7) α).natDegree ≤ 6 := by
    rw [← hdeg]; exact natDegree_le_of_dvd hmd hmonic.ne_zero
  have hge : 6 ≤ (minpoly (ZMod 7) α).natDegree := by
    by_contra hlt
    push Not at hlt
    have hpos := minpoly.natDegree_pos hint
    generalize (minpoly (ZMod 7) α).natDegree = d at *
    interval_cases d <;> norm_num at hdvd
  have heq : f = minpoly (ZMod 7) α :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic hmd (by omega)
  rw [heq]
  exact minpoly.irreducible hint

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro H
  have := H 0 2
  apply this
  simpa using son18_irr
