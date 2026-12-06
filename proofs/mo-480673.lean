import OMAStatements.S_mo_480673
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open OMA.S_mo_480673 Real

lemma son52_pt (N : ℕ) (x : ℝ) :
    (((‖∑ n ∈ Finset.range (N + 1), Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖
        ^ 2 : ℝ)) : ℂ) =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        Complex.exp (2 * π * Complex.I * ((((2 : ℝ) ^ m - (2:ℝ) ^ n) * x : ℝ) : ℂ)) := by
  set S := ∑ n ∈ Finset.range (N + 1), Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ)) with hS
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  rw [hS, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]
  push_cast
  ring

lemma son52_int (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * ((((2 : ℝ) ^ m - (2:ℝ) ^ n) * x : ℝ) : ℂ)) =
      if m = n then 1 else 0 := by
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg h]
    have hne : (2 : ℝ) ^ m - 2 ^ n ≠ 0 := by
      intro h0
      have := pow_right_injective₀ (a := (2:ℝ)) (by norm_num) (by norm_num) (sub_eq_zero.1 h0)
      exact h this
    set c : ℂ := 2 * π * Complex.I * (((2:ℝ) ^ m - (2:ℝ) ^ n : ℝ) : ℂ) with hc
    have hc0 : c ≠ 0 := by
      rw [hc]
      apply mul_ne_zero
      · apply mul_ne_zero
        · simp [Real.pi_ne_zero]
        · exact Complex.I_ne_zero
      · exact_mod_cast hne
    have : (fun x : ℝ => Complex.exp (2 * π * Complex.I * ((((2 : ℝ) ^ m - (2:ℝ) ^ n) * x : ℝ) : ℂ)))
        = fun x : ℝ => Complex.exp (c * (x : ℂ)) := by
      funext x; congr 1; rw [hc]; push_cast; ring
    rw [this, integral_exp_mul_complex hc0]
    have h1 : Complex.exp (c * ((1:ℝ):ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I ((2:ℤ) ^ m - 2 ^ n)
      rw [← this]; congr 1; rw [hc]; push_cast; ring
    rw [h1]; simp

theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [son52_pt]
  rw [intervalIntegral.integral_finset_sum]
  · have : ∀ m ∈ Finset.range (N + 1),
        ∫ x in (0 : ℝ)..1, ∑ n ∈ Finset.range (N + 1),
          Complex.exp (2 * π * Complex.I * ((((2 : ℝ) ^ m - (2:ℝ) ^ n) * x : ℝ) : ℂ)) = 1 := by
      intro m hm
      rw [intervalIntegral.integral_finset_sum]
      · simp only [son52_int]
        simp [hm]
      · intro n _
        apply Continuous.intervalIntegrable
        fun_prop
    rw [Finset.sum_congr rfl this]
    simp
  · intro m _
    apply Continuous.intervalIntegrable
    fun_prop
