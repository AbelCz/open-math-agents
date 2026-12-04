import OMAStatements.S_arxiv_1907_04714

namespace Fab4Q

theorem key (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (a : E →L[ℂ] F) (b : F →L[ℂ] E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hab : a.comp b = ContinuousLinearMap.id ℂ F) :
    ContinuousLinearMap.adjoint a = b := by
  ext y
  have haby : a (b y) = y := by
    have := congrArg (fun f : F →L[ℂ] F => f y) hab
    simpa using this
  have h1 : ‖ContinuousLinearMap.adjoint a y‖ ≤ ‖y‖ := by
    have h := (ContinuousLinearMap.adjoint a).le_opNorm y
    have hn : ‖ContinuousLinearMap.adjoint a‖ = ‖a‖ := ContinuousLinearMap.adjoint.norm_map a
    rw [hn] at h
    exact h.trans (by nlinarith [norm_nonneg y])
  have h2 : ‖b y‖ ≤ ‖y‖ := (b.le_opNorm y).trans (by nlinarith [norm_nonneg y])
  have h3 : RCLike.re (inner ℂ (ContinuousLinearMap.adjoint a y) (b y)) = ‖y‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_left, haby]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) y
  have h4 := @norm_sub_sq ℂ E _ _ _ (ContinuousLinearMap.adjoint a y) (b y)
  rw [h3] at h4
  have h5 : ‖ContinuousLinearMap.adjoint a y - b y‖ ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg (ContinuousLinearMap.adjoint a y), norm_nonneg (b y), norm_nonneg y]
  have h6 : ‖ContinuousLinearMap.adjoint a y - b y‖ = 0 := by
    nlinarith [norm_nonneg (ContinuousLinearMap.adjoint a y - b y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h6)

end Fab4Q

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04714.main := by
  intro E F _ _ _ _ _ _ a b ha hb hab
  have hk := Fab4Q.key E F a b ha hb hab
  have hk' : a = ContinuousLinearMap.adjoint b := by
    rw [← hk, ContinuousLinearMap.adjoint_adjoint]
  refine ⟨?_, hk'⟩
  rw [← hk']
  exact hab
