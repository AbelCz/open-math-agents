import OMAStatements.S_mo_243233
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- Problem: Sufficient condition for the unique solvability of Dirichlet problem of Hamilton-Jacobi equation
-- Upstream: formal-conjectures statements/mo-243233.lean:0 (declaration OMA.S_mo_243233.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_243233 Filter Topology in
theorem son44_right {φ : ℝ → ℝ} {a : ℝ} (hφ : HasDerivAt φ a 0) {g : ℝ → ℝ} {L : ℝ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 L)) (h : ∀ᶠ y in 𝓝[>] 0, g y ≤ (φ y - φ 0) / y) : L ≤ a := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hφ
  have h2 : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 a) :=
    h1.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
  refine le_of_tendsto_of_tendsto hg h2 ?_
  filter_upwards [h] with y hy
  rw [slope_def_field]; simpa using hy

open OMA.S_mo_243233 Filter Topology in
theorem son44_left {φ : ℝ → ℝ} {a : ℝ} (hφ : HasDerivAt φ a 0) {g : ℝ → ℝ} {L : ℝ}
    (hg : Tendsto g (𝓝[<] 0) (𝓝 L)) (h : ∀ᶠ y in 𝓝[<] 0, (φ y - φ 0) / y ≤ g y) : a ≤ L := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hφ
  have h2 : Tendsto (slope φ 0) (𝓝[<] 0) (𝓝 a) :=
    h1.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))
  refine le_of_tendsto_of_tendsto h2 hg ?_
  filter_upwards [h] with y hy
  rw [slope_def_field]; simpa using hy

open OMA.S_mo_243233 in
theorem son44_sInf (p : ℝ) : sInf ((fun b => b * p) '' Set.Icc (-1 : ℝ) 1) = -|p| := by
  apply IsLeast.csInf_eq
  constructor
  · rcases le_total 0 p with hp | hp
    · exact ⟨-1, ⟨le_refl _, by norm_num⟩, by simp [abs_of_nonneg hp]⟩
    · exact ⟨1, ⟨by norm_num, le_refl _⟩, by simp [abs_of_nonpos hp]⟩
  · rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
    have h1 : |b * p| ≤ |p| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨hb1, hb2⟩)
    linarith [neg_abs_le (b * p)]

open OMA.S_mo_243233 in
theorem son44_F (r p : ℝ) : F r p = |p| + r - 1 := by
  unfold F; rw [son44_sInf]; ring

open OMA.S_mo_243233 Filter Topology in
theorem son44_right2 {φ : ℝ → ℝ} {a : ℝ} (hφ : HasDerivAt φ a 0) {g : ℝ → ℝ} {L : ℝ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 L)) (h : ∀ᶠ y in 𝓝[>] 0, (φ y - φ 0) / y ≤ g y) : a ≤ L := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hφ
  have h2 : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 a) :=
    h1.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
  refine le_of_tendsto_of_tendsto h2 hg ?_
  filter_upwards [h] with y hy
  rw [slope_def_field]; simpa using hy

open OMA.S_mo_243233 in
theorem son44_der : ∀ x : ℝ, x ≠ 0 → ∃ d, HasDerivAt u d x ∧ |d| + u x - 1 = 0 := by
  intro x hx
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h1 : HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + -y)) (-(Real.exp (-1 + -x) * (-1))) x := by
      have := (((hasDerivAt_id x).neg).const_add (-1)).exp.const_sub 1
      simpa using this
    have h2 : u =ᶠ[nhds x] fun y : ℝ => 1 - Real.exp (-1 + -y) := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      simp [u, abs_of_neg (show y < 0 from hy)]
    refine ⟨_, h1.congr_of_eventuallyEq h2, ?_⟩
    simp [u, abs_of_neg hneg, abs_of_pos (Real.exp_pos _)]
  · have h1 : HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + y)) (-(Real.exp (-1 + x) * 1)) x := by
      have := (((hasDerivAt_id x)).const_add (-1)).exp.const_sub 1
      simpa using this
    have h2 : u =ᶠ[nhds x] fun y : ℝ => 1 - Real.exp (-1 + y) := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      simp [u, abs_of_pos (show 0 < y from hy)]
    refine ⟨_, h1.congr_of_eventuallyEq h2, ?_⟩
    simp [u, abs_of_pos hpos, abs_of_pos (Real.exp_pos _)]

open OMA.S_mo_243233 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_243233.main := by
  refine ⟨?_, by simp [u], by simp [u], ?_, ?_⟩
  · have : Continuous u := by unfold u; fun_prop
    exact this.continuousOn
  · intro x hx φ hφ hmax
    by_cases hx0 : x = 0
    · subst hx0
      have hu0 : u 0 = 1 - Real.exp (-1) := by simp [u]
      have hev : ∀ᶠ y in nhds (0 : ℝ), u y - φ y ≤ u 0 - φ 0 := hmax
      have hder := hφ.hasDerivAt
      have key : ∀ t : ℝ, Real.exp t - 1 ≤ t * Real.exp t := by
        intro t
        have h := Real.add_one_le_exp (-t)
        have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
        nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos t).le]
      have hR : -Real.exp (-1) ≤ deriv φ 0 := by
        refine son44_right hder (g := fun y => -Real.exp (-1) * Real.exp y) (L := -Real.exp (-1)) ?_ ?_
        · have := (Continuous.tendsto (by fun_prop : Continuous fun y : ℝ => -Real.exp (-1) * Real.exp y) 0)
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy hy0
          have hy0' : 0 < y := hy0
          rw [le_div_iff₀ hy0']
          have e1 : u y = 1 - Real.exp (-1) * Real.exp y := by
            simp [u, abs_of_pos hy0', Real.exp_add]
          have := key y
          have h3 := Real.exp_pos (-1)
          nlinarith [mul_le_mul_of_nonneg_left this h3.le]
      have hL : deriv φ 0 ≤ Real.exp (-1) := by
        refine son44_left hder (g := fun y => Real.exp (-1) * Real.exp (-y)) (L := Real.exp (-1)) ?_ ?_
        · have := (Continuous.tendsto (by fun_prop : Continuous fun y : ℝ => Real.exp (-1) * Real.exp (-y)) 0)
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy hy0
          have hy0' : y < 0 := hy0
          rw [div_le_iff_of_neg hy0']
          have e1 : u y = 1 - Real.exp (-1) * Real.exp (-y) := by
            simp [u, abs_of_neg hy0', Real.exp_add]
          have h := Real.add_one_le_exp y
          have e : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
          have h3 := Real.exp_pos (-1)
          have h4 : Real.exp (-y) * (y + 1) ≤ 1 := by
            nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-y)).le]
          nlinarith [mul_le_mul_of_nonneg_left h4 h3.le]
      rw [son44_F, hu0]
      have := abs_le.2 ⟨hR, hL⟩
      linarith
    · obtain ⟨d, hd, hd0⟩ := son44_der x hx0
      have h1 : HasDerivAt (fun y => u y - φ y) (d - deriv φ x) x := hd.sub hφ.hasDerivAt
      have h2 := hmax.hasDerivAt_eq_zero h1
      have : deriv φ x = d := by linarith
      rw [son44_F, this]; linarith
  · intro x hx φ hφ hmin
    by_cases hx0 : x = 0
    · subst hx0
      have hu0 : u 0 = 1 - Real.exp (-1) := by simp [u]
      have hev : ∀ᶠ y in nhds (0 : ℝ), u 0 - φ 0 ≤ u y - φ y := hmin
      have hder := hφ.hasDerivAt
      have hR : deriv φ 0 ≤ -Real.exp (-1) := by
        refine son44_right2 hder (g := fun _ => -Real.exp (-1)) (L := -Real.exp (-1)) tendsto_const_nhds ?_
        filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy hy0
        have hy0' : 0 < y := hy0
        rw [div_le_iff₀ hy0']
        have e1 : u y = 1 - Real.exp (-1) * Real.exp y := by
          simp [u, abs_of_pos hy0', Real.exp_add]
        have h := Real.add_one_le_exp y
        have h3 := Real.exp_pos (-1)
        nlinarith [mul_le_mul_of_nonneg_left h h3.le]
      rw [son44_F, hu0]
      have := neg_le_abs (deriv φ 0)
      linarith
    · obtain ⟨d, hd, hd0⟩ := son44_der x hx0
      have h1 : HasDerivAt (fun y => u y - φ y) (d - deriv φ x) x := hd.sub hφ.hasDerivAt
      have h2 := hmin.hasDerivAt_eq_zero h1
      have : deriv φ x = d := by linarith
      rw [son44_F, this]; linarith
