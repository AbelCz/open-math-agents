import OMAStatements.S_arxiv_2408_06470

theorem Fab4AC.young (q α A L B : ℝ) (hq : 1 < q) (hα : 0 < α) (hA : 0 ≤ A) (hL : 0 < L)
    (hB : 0 ≤ B) :
    A * (L * B) ≤ α / 2 * A ^ q +
      (1 / (q / (q - 1))) * (2 / (q * α)) ^ (1 / (q - 1)) * L ^ (q / (q - 1)) * B ^ (q / (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hx : 0 ≤ q * α / 2 := by positivity
  have hy : 0 ≤ 2 / (q * α) := by positivity
  have hδε : (q * α / 2) ^ (1 / q) * (2 / (q * α)) ^ (1 / q) = 1 := by
    rw [← Real.mul_rpow hx hy]
    have : q * α / 2 * (2 / (q * α)) = 1 := by field_simp
    rw [this, Real.one_rpow]
  have hδ0 : 0 ≤ (q * α / 2) ^ (1 / q) := Real.rpow_nonneg hx _
  have hε0 : 0 ≤ (2 / (q * α)) ^ (1 / q) := Real.rpow_nonneg hy _
  have hpq : q.HolderConjugate (q / (q - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    field_simp
    ring
  have Y := Real.young_inequality_of_nonneg (a := (q * α / 2) ^ (1 / q) * A)
    (b := (2 / (q * α)) ^ (1 / q) * (L * B)) (mul_nonneg hδ0 hA)
    (mul_nonneg hε0 (mul_nonneg hL.le hB)) hpq
  rw [Real.mul_rpow hδ0 hA, Real.mul_rpow hε0 (mul_nonneg hL.le hB), Real.mul_rpow hL.le hB,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at Y
  have e1 : 1 / q * q = 1 := by field_simp
  have e2 : 1 / q * (q / (q - 1)) = 1 / (q - 1) := by field_simp
  rw [e1, e2, Real.rpow_one] at Y
  have e3 : A * (L * B) = (q * α / 2) ^ (1 / q) * A * ((2 / (q * α)) ^ (1 / q) * (L * B)) := by
    linear_combination (-(A * (L * B))) * hδε
  rw [e3]
  refine Y.trans (le_of_eq ?_)
  field_simp

open NormedSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06470.main := by
  intro X _ _ _ _ Xh _ K Kh S _ _ _ _ _ hKS f fh ell u uh q alpha L hu huh huhS hq hα hVI hVIh hmono hL hLip
  intro q' Rh C
  have hb : ∀ vh ∈ Kh, alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤
      (f u - ell) (vh - u) + (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q' := by
    intro vh hvh
    have h1 := hmono u (hKS hu) uh huhS
    have h2 := hVIh vh hvh
    have h3 := hLip Rh u (hKS hu) uh huhS (le_max_left _ _) (le_max_right _ _)
    have h4 : (f u - f uh) (u - vh) ≤ ‖f u - f uh‖ * ‖u - vh‖ :=
      le_trans (le_abs_self _) ((f u - f uh).le_opNorm (u - vh))
    have hLR : 0 < L Rh := hL Rh (le_trans (norm_nonneg u) (le_max_left _ _))
    have hY := Fab4AC.young q alpha ‖u - uh‖ (L Rh) ‖vh - u‖ hq hα (norm_nonneg _) hLR (norm_nonneg _)
    have h5 : ‖f u - f uh‖ * ‖u - vh‖ ≤ ‖u - uh‖ * (L Rh * ‖vh - u‖) := by
      rw [norm_sub_rev u vh]
      have := mul_le_mul_of_nonneg_right h3 (norm_nonneg (vh - u))
      linarith
    have hid : (f u - f uh) (u - uh) = (f u - ell) (u - uh) + (f u - ell) (vh - u)
        + (f uh - fh uh) (uh - vh) + (f u - f uh) (u - vh) + (ell (vh - uh) - fh uh (vh - uh)) := by
      simp only [ContinuousLinearMap.sub_apply, map_sub]
      ring
    have hC : C * ‖vh - u‖ ^ q' = (1 / (q / (q - 1))) * (2 / (q * alpha)) ^ (1 / (q - 1)) *
        L Rh ^ (q / (q - 1)) * ‖vh - u‖ ^ (q / (q - 1)) := rfl
    rw [hC]
    linarith
  have := le_csInf (Set.Nonempty.image _ ⟨uh, huh⟩)
    (by rintro _ ⟨vh, hvh, rfl⟩; exact hb vh hvh :
      ∀ b ∈ (fun vh : X => (f u - ell) (vh - u) +
        (f uh - fh uh) (uh - vh) + C * ‖vh - u‖ ^ q') '' Kh,
        alpha / 2 * ‖u - uh‖ ^ q - (f u - ell) (u - uh) ≤ b)
  linarith
