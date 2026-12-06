import OMAStatements.S_mo_338042
import Mathlib

open Complex Real Filter Topology MeasureTheory

namespace Son18

lemma coeff_deriv (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) (hp : Function.Periodic u (2 * π)) (n : ℤ)
    (hn : n ≠ 0) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) u n * (I * n) =
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) (deriv u) n := by
  have hd : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    ((hu.differentiable (by norm_num)) x).hasDerivAt
  have hc : Continuous (deriv u) := by
    have := (contDiff_one_iff_deriv.mp hu).2
    exact this
  have h := fourierCoeffOn_of_hasDerivAt (by positivity : (0 : ℝ) < 2 * Real.pi) hn
    (fun x _ => hd x) (hc.intervalIntegrable _ _)
  have h0 : u (2 * π) = u 0 := by simpa using hp 0
  rw [h, h0]
  simp only [sub_self, mul_zero, zero_sub, sub_zero]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hnn : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp
  push_cast
  ring

lemma coeff_iter : ∀ (j : ℕ) (u : ℝ → ℂ), ContDiff ℝ j u → Function.Periodic u (2 * π) →
    ∀ n : ℤ, n ≠ 0 →
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) u n * (I * n) ^ j =
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) (iteratedDeriv j u) n := by
  intro j
  induction j with
  | zero => intro u _ _ n _; simp
  | succ j ih =>
    intro u hu hp n hn
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
    have hdp : Function.Periodic (deriv u) (2 * π) := by
      intro x
      have := congrArg deriv (funext hp : (fun x => u (x + 2 * π)) = u)
      have h2 : deriv (fun x => u (x + 2 * π)) x = deriv u (x + 2 * π) := by
        rw [deriv_comp_add_const]
      rw [← h2, this]
    have hdc : ContDiff ℝ j (deriv u) := by
      have := (contDiff_succ_iff_deriv (n := j) (f := u)).mp hu
      exact this.2.2
    rw [iteratedDeriv_succ', pow_succ, ← ih (deriv u) hdc hdp n hn, ← coeff_deriv u hu1 hp n hn]
    ring

lemma decay (w : ℝ → ℂ) (hw : Continuous w) :
    Tendsto (fun n : ℕ => ‖fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) w n‖)
      atTop (𝓝 0) := by
  have hab : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hw.continuousOn
  have hL2 : MemLp w 2 (volume.restrict (Set.Ioc 0 (2 * π))) := by
    refine MemLp.of_bound hw.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x ⟨hx.1.le, hx.2⟩
  have hs := hasSum_sq_fourierCoeffOn hab hL2
  have h1 := hs.summable.tendsto_cofinite_zero
  have h2 : Tendsto (fun n : ℕ => ‖fourierCoeffOn hab w (n : ℤ)‖ ^ 2) atTop (𝓝 0) := by
    have := h1.comp (Nat.cast_injective (R := ℤ)).tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at this
    exact this
  have h3 := h2.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h3

end Son18

theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by
  intro k f g hf hg hfk hgk
  set h : ℝ → ℂ := fun x => ((f (g x) : ℝ) : ℂ) with hh
  have hhc : ContDiff ℝ k h := Complex.ofRealCLM.contDiff.comp (hfk.comp hgk)
  have hhp : Function.Periodic h (2 * π) := fun x => by simp only [hh]; rw [hg x]
  have hcont : Continuous (iteratedDeriv k h) := hhc.continuous_iteratedDeriv k (by exact_mod_cast le_rfl)
  have hd := Son18.decay _ hcont
  refine hd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have := Son18.coeff_iter k h hhc hhp (n : ℤ) hn0
  show _ = (n : ℝ) ^ k * ‖OMA.S_mo_338042.coeff h n‖
  rw [OMA.S_mo_338042.coeff, ← this, norm_mul, norm_pow, norm_mul]
  simp [mul_comm]
