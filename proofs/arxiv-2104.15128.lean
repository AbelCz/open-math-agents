import OMAStatements.S_arxiv_2104_15128

-- Problem: A Norm Functor for Quadratic Algebras
-- Upstream: formal-conjectures statements/arxiv-2104.15128.lean:0 (declaration OMA.S_arxiv_2104_15128.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial OMA.S_arxiv_2104_15128 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  have hev : ∀ r : A, (normPolynomial b T N).eval r = Algebra.norm A (T ^ 2 + r • N) := by
    intro r
    rw [Algebra.norm_eq_matrix_det b]
    unfold normPolynomial
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Polynomial.coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C, map_add, map_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h0 : (normPolynomial b T N).eval 0 = Algebra.norm A T ^ 2 := by
    rw [hev 0]; simp [map_pow]
  have h4 : (normPolynomial b T N).eval (-4) = Algebra.norm A (T ^ 2 - 4 * N) := by
    rw [hev]
    congr 1
    have e4 : (algebraMap A B) 4 = 4 := map_ofNat _ 4
    rw [Algebra.smul_def, map_neg, e4]
    ring
  have hdiv : (normPolynomial b T N).eval (-4) =
      (normPolynomial b T N).divX.eval (-4) * (-4) + (normPolynomial b T N).eval 0 := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add (normPolynomial b T N)]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  rw [← h4, hdiv, h0]
  ring
