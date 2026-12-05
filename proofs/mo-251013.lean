import OMAStatements.S_mo_251013
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by
  intro s hs1 hs2
  have hre : 1 < (s : ℂ).re := by simpa using hs1
  have hz : riemannZeta (s : ℂ) =
      ((∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, Complex.ofReal_tsum]
    congr 1
    ext n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    simp
  have hpos : 0 < (riemannZeta (s : ℂ)).re := by
    rw [hz, Complex.ofReal_re]
    have hsum : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ s) :=
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hs1)
    exact hsum.tsum_pos (fun n => by positivity) 0 (by positivity)
  have hlog : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
  exact mul_neg_of_neg_of_pos hlog hpos
