import OMAStatements.S_mo_363035
import Mathlib

open scoped ContDiff

noncomputable def gfun (x : ℂ) : ℂ := ((Real.sin (x.re ^ 2) : ℝ) : ℂ)

noncomputable def cLIE : ℂ ≃ₗᵢ[ℝ] (ℂ [⋀^Fin 0]→L[ℝ] ℂ) :=
  ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := ℂ) (ι := Fin 0) (F := ℂ)

noncomputable def afun (x : ℂ) : ℂ [⋀^Fin 0]→L[ℝ] ℂ := cLIE (gfun x)

lemma gfun_contDiff : ContDiff ℝ ∞ gfun :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (Complex.reCLM.contDiff.pow 2))

lemma afun_contDiff : ContDiff ℝ ∞ afun :=
  cLIE.toContinuousLinearEquiv.contDiff.comp gfun_contDiff

lemma afun_bound (x : ℂ) : ‖afun x‖ ≤ 1 := by
  unfold afun
  rw [LinearIsometryEquiv.norm_map, gfun, Complex.norm_real]
  exact Real.abs_sin_le_one _

lemma line_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => gfun ((t : ℂ) + s • (1 : ℂ)))
      ((Real.cos ((t + 0) ^ 2) * (2 * (t + 0) ^ (2 - 1) * 1) : ℝ) : ℂ) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => Real.sin ((t + s) ^ 2))
      (Real.cos ((t + 0) ^ 2) * (2 * (t + 0) ^ (2 - 1) * 1)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_add t).pow 2).sin
  have h2 := h1.ofReal_comp
  have hfun : (fun s : ℝ => gfun ((t : ℂ) + s • (1 : ℂ)))
      = fun s : ℝ => ((Real.sin ((t + s) ^ 2) : ℝ) : ℂ) := by
    funext s
    simp [gfun]
  rw [hfun]
  exact h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363035.main) := by
  intro h
  obtain ⟨C, hC⟩ := h ℂ 0 afun afun_contDiff ⟨1, afun_bound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 1)
  have hm1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hmC : C < m := lt_of_le_of_lt (le_max_left _ _) hm
  set t : ℝ := m * Real.sqrt (2 * Real.pi) with ht
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have ht2 : (t + 0) ^ 2 = ((m ^ 2 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [add_zero, ht, mul_pow, Real.sq_sqrt hpi]; push_cast; ring
  have hsq : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have htm : (m : ℝ) ≤ t := by
    rw [ht]; nlinarith
  let v : Fin 1 → ℂ := fun _ => 1
  have hd : DifferentiableAt ℝ afun (t : ℂ) :=
    (afun_contDiff.differentiable (by simp)).differentiableAt
  have e1 := extDeriv_apply hd v
  rw [Fin.sum_univ_one] at e1
  have hfun : (fun y => afun y (Fin.removeNth 0 v)) = gfun := by
    funext y; rfl
  have hgd : HasFDerivAt gfun (fderiv ℝ gfun (t : ℂ)) (t : ℂ) :=
    (gfun_contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => gfun ((t : ℂ) + s • (1 : ℂ)))
      (fderiv ℝ gfun (t : ℂ) 1) 0 := hgd.hasLineDerivAt 1
  have hval := hl.unique (line_deriv t)
  have e2 : extDeriv afun (t : ℂ) v = ((2 * t : ℝ) : ℂ) := by
    rw [e1, hfun]
    simp only [Fin.val_zero, pow_zero, one_smul]
    show fderiv ℝ gfun (t : ℂ) 1 = _
    rw [hval, ht2, Real.cos_nat_mul_two_pi]
    congr 1
    rw [add_zero]; simp
  have hle := (extDeriv afun (t : ℂ)).le_opNorm v
  rw [e2, Complex.norm_real] at hle
  have hprod : ∏ i : Fin 1, ‖v i‖ = 1 := by simp [v]
  rw [hprod, mul_one] at hle
  have habs : |2 * t| = 2 * t := abs_of_nonneg (by linarith)
  rw [Real.norm_eq_abs, habs] at hle
  linarith [hC (t : ℂ)]
