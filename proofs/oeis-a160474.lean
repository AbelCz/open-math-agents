import OMAStatements.S_oeis_a160474
import Mathlib

open Polynomial OMA.S_oeis_a160474

noncomputable section

lemma rd_ne (r : ℕ) : rowDenominator r ≠ 0 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => simp [rowDenominator]
    | 1 =>
      simp only [rowDenominator]
      exact_mod_cast (constantInput 1).den_nz
    | r + 2 =>
      have h1 := ih (r + 1) (by omega)
      simp only [rowDenominator, rationalLcm]
      have hx : (rowDenominator (r + 1) * (((r : ℚ) + 2) * (2 * r + 5) / 2)) ≠ 0 := by
        have : ((r : ℚ) + 2) ≠ 0 := by positivity
        have : (2 * (r : ℚ) + 5) ≠ 0 := by positivity
        simp [h1, *]
      have hnum : (rowDenominator (r + 1) * (((r : ℚ) + 2) * (2 * r + 5) / 2)).num ≠ 0 := by
        simpa using hx
      have hy : (constantInput (r + 2)).den ≠ 0 := (constantInput (r + 2)).den_nz
      refine div_ne_zero ?_ ?_
      · have : ((rowDenominator (r + 1) * (((r : ℚ) + 2) * (2 * r + 5) / 2)).num.natAbs *
            (((constantInput (r + 2)).den : ℚ)).den).lcm
            ((((constantInput (r + 2)).den : ℚ)).num.natAbs *
              (rowDenominator (r + 1) * (((r : ℚ) + 2) * (2 * r + 5) / 2)).den) ≠ 0 := by
          refine Nat.lcm_ne_zero ?_ ?_
          · exact mul_ne_zero (by simpa using hnum) (Rat.den_nz _)
          · refine mul_ne_zero ?_ (Rat.den_nz _)
            simpa using hy
        exact_mod_cast this
      · exact mul_ne_zero (by exact_mod_cast (Rat.den_nz _)) (by exact_mod_cast (Rat.den_nz _))

lemma zp_succ (r : ℕ) :
    zetaPolynomial (r + 1) = C (rowDenominator (r + 1) * constantInput (r + 1)) +
      C (rowDenominator (r + 1) / rowDenominator r * stepScale (r + 1)) *
        ((X - C (((r + 1 : ℕ) : ℚ) ^ 2)) * zetaPolynomial r) := by
  have hD := rd_ne r
  unfold zetaPolynomial
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [Finset.Ioc_self, Finset.prod_empty, mul_one, mul_add]
  have : ∀ j ∈ Finset.Icc 1 r, C (constantInput j) * ∏ k ∈ Finset.Ioc j (r + 1),
      (C (stepScale k) * (X - C ((k : ℚ) ^ 2))) =
      (C (stepScale (r + 1)) * (X - C (((r + 1 : ℕ) : ℚ) ^ 2))) *
        (C (constantInput j) * ∏ k ∈ Finset.Ioc j r, (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))) := by
    intro j hj
    rw [Finset.prod_Ioc_succ_top (by simpa using (Finset.mem_Icc.1 hj).2)]
    ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  have hC : C (rowDenominator (r + 1) / rowDenominator r) * C (rowDenominator r) =
      C (rowDenominator (r + 1)) := by
    rw [← C_mul]; congr 1; field_simp
  rw [map_mul, map_mul]
  linear_combination
    (-(C (stepScale (r + 1)) * (X - C (((r + 1 : ℕ) : ℚ) ^ 2)) *
      ∑ i ∈ Finset.Icc 1 r, C (constantInput i) *
        ∏ k ∈ Finset.Ioc i r, (C (stepScale k) * (X - C ((k : ℚ) ^ 2))))) * hC

theorem OMA.solution : type_of% @OMA.S_oeis_a160474.main := by
  intro n m hn hm
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
  have e1 : k + 3 - 1 = (k + 1) + 1 := by omega
  have e2 : k + 3 - 1 - 1 = k + 1 := by omega
  have hzl : zl (k + 3) = rowDenominator (k + 2) / rowDenominator (k + 1) * stepScale (k + 2) := by
    have hD := rd_ne (k + 1)
    unfold zl a160476 stepScale
    have f1 : 2 * (k + 3) - 3 = 2 * k + 3 := by omega
    have f2 : 2 * (k + 3) - 1 = 2 * k + 5 := by omega
    have f3 : 2 * (k + 3 - 1) - 3 = 2 * k + 1 := by omega
    have f4 : 2 * (k + 3 - 1) - 1 = 2 * k + 3 := by omega
    have f5 : k + 3 - 1 - 1 = k + 1 := by omega
    have f6 : k + 3 - 1 = k + 2 := by omega
    rw [f1, f2, f3, f4, f5, f6]
    have g1 : (2 * k + 5).factorial = (2 * k + 5) * (2 * k + 4) * (2 * k + 3).factorial := by
      rw [show 2 * k + 5 = (2 * k + 4) + 1 from rfl, Nat.factorial_succ,
        show 2 * k + 4 = (2 * k + 3) + 1 from rfl, Nat.factorial_succ]; ring
    have g2 : (2 * k + 3).factorial = (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
      rw [show 2 * k + 3 = (2 * k + 2) + 1 from rfl, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 from rfl, Nat.factorial_succ]; ring
    have hf : ((2 * k + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    rw [g1]
    push_cast
    have : (2 * (k : ℚ) + 3) ≠ 0 := by positivity
    have : (2 * (k : ℚ) + 5) ≠ 0 := by positivity
    have : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
    have : ((k : ℚ) + 2) ≠ 0 := by positivity
    have : (2 * ((k + 2 : ℕ) : ℚ) + 1) ≠ 0 := by push_cast; positivity
    have : (k + 2 : ℕ) ≠ 0 := by omega
    field_simp
    ring
  have z1 : zeta (k + 3) (l + 2) = (zetaPolynomial (k + 1 + 1)).coeff (l + 1) := by
    simp [zeta]
  have z2 : zeta (k + 3 - 1) (l + 2 - 1) = (zetaPolynomial (k + 1)).coeff l := by
    simp [zeta]
  have z3 : zeta (k + 3 - 1) (l + 2) = (zetaPolynomial (k + 1)).coeff (l + 1) := by
    simp [zeta]
  rw [z1, z2, z3, hzl, zp_succ (k + 1)]
  simp only [coeff_add, coeff_C, if_neg (Nat.succ_ne_zero l), zero_add, coeff_C_mul, sub_mul,
    coeff_sub, coeff_X_mul, coeff_C_mul]
  push_cast
  ring
