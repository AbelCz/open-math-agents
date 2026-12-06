import OMAStatements.S_mo_230618

open OMA.S_mo_230618
open scoped InnerProductSpace

lemma ext_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e x : E) :
    ∃ L : E →L[ℝ] E, HasFDerivAt (extension e) L x ∧
      ∀ u, L u = ⟪x, u⟫_ℝ • e - ⟪e, u⟫_ℝ • x - ⟪e, x⟫_ℝ • u := by
  have hid : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
  have hxx := hid.inner ℝ hid
  have hex := (hasFDerivAt_const e x).inner ℝ hid
  have h1 : HasFDerivAt (fun y : E => (1 / 2 : ℝ) * (1 + ⟪y, y⟫_ℝ)) _ x :=
    ((hasFDerivAt_const (1:ℝ) x).add hxx).const_mul (1 / 2 : ℝ)
  have h2 := h1.smul (hasFDerivAt_const e x)
  have h3 := hex.smul hid
  have h4 := h2.sub h3
  refine ⟨_, h4, fun u => ?_⟩
  simp [fderivInnerCLM_apply]
  rw [real_inner_comm x u]
  have : (2⁻¹ * (⟪x, u⟫_ℝ + ⟪x, u⟫_ℝ)) = ⟪x, u⟫_ℝ := by ring
  rw [this]; abel

theorem OMA.solution : type_of% @OMA.S_mo_230618.main := by
  intro E _ _ e
  refine ⟨?_, ?_, ?_⟩
  · unfold extension
    have c1 : ContDiff ℝ ⊤ (fun x : E => ⟪x, x⟫_ℝ) := contDiff_id.inner ℝ contDiff_id
    have c2 : ContDiff ℝ ⊤ (fun x : E => ⟪e, x⟫_ℝ) := contDiff_const.inner ℝ contDiff_id
    exact ((contDiff_const.mul (contDiff_const.add c1)).smul contDiff_const).sub (c2.smul contDiff_id)
  · intro x hx
    simp only [extension, hx]
    norm_num
  · intro x u v
    obtain ⟨L, hL, hLu⟩ := ext_deriv e x
    rw [hL.fderiv, hLu u, hLu v]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, real_inner_comm, conj_trivial]
    ring
