import OMAStatements.S_arxiv_2610_41141
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2610_41141 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41141.main := by
  intro X H _ _ _ _ flow koopman acts t x
  apply ext_inner_left ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, RKHS.inner_kerFun, RKHS.inner_kerFun, acts]
