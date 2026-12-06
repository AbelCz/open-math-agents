import OMAStatements.S_arxiv_2405_00947

-- Problem: Co-Optimization of EV Charging Control and Incentivization for Enhanced Power System Stability
-- Upstream: formal-conjectures statements/arxiv-2405.00947.lean:0 (declaration OMA.S_arxiv_2405_00947.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2405_00947 InnerProductSpace Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947.main := by
  intro m n L B₁ B₂ β demand current hL
  have key : ∀ {k l : ℕ} (S : Vec l →L[ℝ] Vec k) (S' : Vec k → Vec l) (T : Vec k →L[ℝ] Vec k)
      (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hS : ∀ h x, ⟪S h, x⟫_ℝ = ⟪h, S' x⟫_ℝ)
      (b0 : Vec k) (e0 : Vec l),
      HasGradientAt (fun e : Vec l => ⟪b0 + S e, T (b0 + S e)⟫_ℝ)
        ((2 : ℝ) • S' (T (b0 + S e0))) e0 := by
    intro k l S S' T hT hS b0 e0
    have h1 : HasFDerivAt (fun e : Vec l => b0 + S e) S e0 := S.hasFDerivAt.const_add b0
    have h2 : HasFDerivAt (fun e : Vec l => T (b0 + S e)) (T.comp S) e0 := T.hasFDerivAt.comp e0 h1
    have h3 := h1.inner ℝ h2
    have e : (InnerProductSpace.toDual ℝ (Vec l)) ((2 : ℝ) • S' (T (b0 + S e0))) =
        (fderivInnerCLM ℝ (b0 + S e0, T (b0 + S e0))).comp (S.prod (T.comp S)) := by
      ext h
      simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, inner_smul_left]
      have a1 : ⟪S' (T (b0 + S e0)), h⟫_ℝ = ⟪S h, T (b0 + S e0)⟫_ℝ := by
        rw [real_inner_comm, ← hS]
      have a2 : ⟪b0 + S e0, T (S h)⟫_ℝ = ⟪S h, T (b0 + S e0)⟫_ℝ := by
        rw [← hT, real_inner_comm]
      rw [a1, a2]
      simp
      ring
    rw [hasGradientAt_iff_hasFDerivAt, e]
    exact h3
  have sym : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ), M.IsHermitian →
      ∀ x y : Vec k, ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
    intro k M hM x y
    have := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
    rw [hM.eq] at this
    calc ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, LinearMap.adjoint M.toEuclideanLin y⟫_ℝ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪x, M.toEuclideanLin y⟫_ℝ := by rw [← this]
  constructor
  · have hh := key (LinearMap.toContinuousLinearMap B₂.toEuclideanLin)
      (fun x => B₂ᵀ.toEuclideanLin x) (LinearMap.toContinuousLinearMap L.toEuclideanLin)
      (fun x y => sym L hL.isHermitian x y)
      (by
        intro h x
        have := Matrix.toEuclideanLin_conjTranspose_eq_adjoint B₂
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
        simp only [LinearMap.coe_toContinuousLinearMap', this, LinearMap.adjoint_inner_right])
      B₁ 0
    have e : gramianObjective L B₁ B₂ = fun e : Vec n =>
        ⟪B₁ + (LinearMap.toContinuousLinearMap B₂.toEuclideanLin) e,
          (LinearMap.toContinuousLinearMap L.toEuclideanLin)
            (B₁ + (LinearMap.toContinuousLinearMap B₂.toEuclideanLin) e)⟫_ℝ := by
      funext e
      simp [gramianObjective]
    rw [e]
    convert hh using 2
    simp
  · have hh := key (ContinuousLinearMap.id ℝ (Vec n))
      (fun x => x) (LinearMap.toContinuousLinearMap (Matrix.diagonal β).toEuclideanLin)
      (fun x y => sym _ (Matrix.isHermitian_diagonal_of_self_adjoint _ (by
        ext i; simp)) x y)
      (by intro h x; simp) (-demand) current
    have e : incentiveObjective β demand = fun e : Vec n =>
        ⟪-demand + (ContinuousLinearMap.id ℝ (Vec n)) e,
          (LinearMap.toContinuousLinearMap (Matrix.diagonal β).toEuclideanLin)
            (-demand + (ContinuousLinearMap.id ℝ (Vec n)) e)⟫_ℝ := by
      funext e
      simp [incentiveObjective, sub_eq_add_neg, add_comm]
    rw [e]
    have e2 : (-demand + (ContinuousLinearMap.id ℝ (Vec n)) current) = current - demand := by
      simp [sub_eq_add_neg, add_comm]
    rw [e2] at hh
    simpa using hh


