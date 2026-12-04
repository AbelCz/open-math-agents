import OMAStatements.S_mo_321989
import Mathlib

theorem OMA.d1 (F : ℝ × ℝ → ℝ) (hF : Differentiable ℝ F) (t x : ℝ) :
    deriv (fun s => F (s, x)) t = fderiv ℝ F (t, x) (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hF (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv

theorem OMA.d2 (F : ℝ × ℝ → ℝ) (hF : Differentiable ℝ F) (t x : ℝ) :
    deriv (fun z => F (t, z)) x = fderiv ℝ F (t, x) (0, 1) := by
  have h1 : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hF (t, x)).hasFDerivAt.comp_hasDerivAt x h1).deriv

theorem OMA.solution : type_of% @OMA.S_mo_321989.main := by
  rintro T hT ⟨f, hf, hT0, -, hpde⟩
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hGd : Differentiable ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) := hG.differentiable (by norm_num)
  have e1 : ∀ t, deriv (fun s => f (s, 0)) t = fderiv ℝ f (t, 0) (1, 0) := fun t => OMA.d1 f hfd t 0
  have e2 : ∀ t, deriv (fun y => deriv (fun z => f (t, z)) y) 0
      = fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (t, 0) (0, 1) := by
    intro t
    have : (fun y => deriv (fun z => f (t, z)) y) = fun y => (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (t, y) := by
      funext y
      exact OMA.d2 f hfd t y
    rw [this]
    exact OMA.d2 _ hGd t 0
  have hc1 : Continuous (fun t : ℝ => fderiv ℝ f (t, 0) (1, 0)) := by
    have := hf.continuous_fderiv (by norm_num)
    fun_prop
  have hc2 : Continuous (fun t : ℝ => fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (t, 0) (0, 1)) := by
    have := hG.continuous_fderiv (by norm_num)
    fun_prop
  have hclosed : IsClosed {t : ℝ | 4 * fderiv ℝ f (t, 0) (1, 0)
      * fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (t, 0) (0, 1) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hsub : Set.Ico (0 : ℝ) T ⊆ {t : ℝ | 4 * fderiv ℝ f (t, 0) (1, 0)
      * fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (0, 1)) (t, 0) (0, 1) = 1} := by
    intro t ht
    have := hpde t ht 0 (by norm_num)
    rw [e1, e2] at this
    exact this
  have hTmem : T ∈ closure (Set.Ico (0 : ℝ) T) := by
    rw [closure_Ico hT.ne]
    exact ⟨hT.le, le_rfl⟩
  have hfin := hclosed.closure_subset_iff.2 hsub hTmem
  simp only [Set.mem_setOf_eq] at hfin
  have hz : deriv (fun y => deriv (fun z => f (T, z)) y) 0 = 0 := by
    have hev : (fun y => deriv (fun z => f (T, z)) y) =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [hmem] with y hy
      have hev2 : (fun z => f (T, z)) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy] with z hz
        exact hT0 z hz
      rw [hev2.deriv_eq]
      simp
    rw [hev.deriv_eq]
    simp
  rw [← e2 T, hz, mul_zero] at hfin
  exact zero_ne_one hfin
