import OMAStatements.S_mo_73015
import Mathlib
open OMA.S_mo_73015 MeasureTheory

lemma taylor_pt (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (m x M : ℝ)
    (hM : ∀ t ∈ Set.uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  by_cases hne : m = x
  · subst hne; simp [quadraticTaylor]
  have hUD : UniqueDiffOn ℝ (Set.uIcc m x) := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Set.uIcc_of_le h.le]; exact uniqueDiffOn_Icc h
    · rw [Set.uIcc_of_ge h.le]; exact uniqueDiffOn_Icc h
  have hc : ∀ n : ℕ, ContDiff ℝ (n : WithTop ℕ∞) g := fun n => hg.of_le le_top
  have hmem : m ∈ Set.uIcc m x := Set.left_mem_uIcc
  have hsub : Set.uIoo m x ⊆ Set.uIcc m x := fun y hy => Set.Ioo_subset_Icc_self hy
  have hf' : DifferentiableOn ℝ (iteratedDerivWithin 2 g (Set.uIcc m x)) (Set.uIoo m x) := by
    have hd : Differentiable ℝ (iteratedDeriv 2 g) :=
      (hg.differentiable_iteratedDeriv 2 (WithTop.coe_lt_top _))
    refine hd.differentiableOn.congr (fun y hy => ?_)
    exact iteratedDerivWithin_eq_iteratedDeriv hUD (hc 2).contDiffAt (hsub hy)
  obtain ⟨x', hx', heq⟩ := taylor_mean_remainder_lagrange (n := 2) hne (hc 2).contDiffOn hf'
  rw [iteratedDerivWithin_eq_iteratedDeriv hUD (hc 3).contDiffAt (hsub hx')] at heq
  have hT : taylorWithinEval g 2 (Set.uIcc m x) m x = quadraticTaylor g m x := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have e1 : iteratedDerivWithin 1 g (Set.uIcc m x) m = deriv g m := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hUD (hc 1).contDiffAt hmem]
      simp
    have e2 : iteratedDerivWithin 2 g (Set.uIcc m x) m = iteratedDeriv 2 g m := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hUD (hc 2).contDiffAt hmem]
    have e0 : iteratedDerivWithin 0 g (Set.uIcc m x) m = g m := by simp
    rw [e0, e1, e2]
    simp [quadraticTaylor, Nat.factorial]
    ring
  rw [hT] at heq
  rw [heq]
  have hb := hM x' (hsub hx')
  rw [abs_div, abs_mul, abs_pow]
  have h6 : |((Nat.factorial (2 + 1) : ℕ) : ℝ)| = 6 := by norm_num [Nat.factorial]
  rw [h6]
  have : |iteratedDeriv 3 g x'| * |x - m| ^ (2 + 1) / 6 ≤ M * |x - m| ^ (2 + 1) / 6 := by
    gcongr
  calc _ ≤ M * |x - m| ^ (2 + 1) / 6 := this
    _ = M / 6 * |x - m| ^ 3 := by ring

theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM m
  have hX1 : MemLp X 1 μ := hX.mono_exponent (by norm_num)
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hI1 : Integrable X μ := memLp_one_iff_integrable.1 hX1
  have hXm : MemLp (fun ω => X ω - m) 3 μ := hX.sub (memLp_const m)
  have hXm2 : MemLp (fun ω => X ω - m) 2 μ := hX2.sub (memLp_const m)
  have hI3 : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    have := hXm.integrable_norm_pow (by norm_num : (3:ℕ) ≠ 0)
    simpa using this
  have hI2 : Integrable (fun ω => (X ω - m) ^ 2) μ := hXm2.integrable_sq
  have hIm : Integrable (fun ω => X ω - m) μ := hI1.sub (integrable_const m)
  have hIT : Integrable (fun ω => quadraticTaylor g m (X ω)) μ := by
    unfold quadraticTaylor
    exact ((integrable_const _).add (hIm.const_mul _)).add (hI2.const_mul _)
  have hmeas : AEStronglyMeasurable (fun ω => g (X ω)) μ :=
    (hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
  have hpt : ∀ᵐ ω ∂μ, |g (X ω) - quadraticTaylor g m (X ω)| ≤ M / 6 * |X ω - m| ^ 3 := by
    filter_upwards [hM] with ω hω
    exact taylor_pt g hg m (X ω) M hω
  have hIg : Integrable (fun ω => g (X ω)) μ := by
    refine Integrable.mono' (hIT.norm.add (hI3.const_mul (M / 6))) hmeas ?_
    filter_upwards [hpt] with ω hω
    have : |g (X ω)| ≤ |quadraticTaylor g m (X ω)| + |g (X ω) - quadraticTaylor g m (X ω)| := by
      have := abs_add_le (quadraticTaylor g m (X ω)) (g (X ω) - quadraticTaylor g m (X ω))
      simpa using this
    simp only [Real.norm_eq_abs, Pi.add_apply]
    linarith
  have hIdiff : Integrable (fun ω => g (X ω) - quadraticTaylor g m (X ω)) μ := hIg.sub hIT
  show |(∫ ω, g (X ω) ∂μ) - (∫ ω, quadraticTaylor g m (X ω) ∂μ)| ≤ M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ
  rw [← integral_sub hIg hIT]
  calc |∫ ω, (g (X ω) - quadraticTaylor g m (X ω)) ∂μ|
      ≤ ∫ ω, |g (X ω) - quadraticTaylor g m (X ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, M / 6 * |X ω - m| ^ 3 ∂μ :=
        integral_mono_ae hIdiff.abs (hI3.const_mul _) hpt
    _ = M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ := integral_const_mul _ _
