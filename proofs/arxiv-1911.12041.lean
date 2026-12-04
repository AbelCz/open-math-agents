import OMAStatements.S_arxiv_1911_12041
import Mathlib

open scoped InnerProductSpace

open OMA.S_arxiv_1911_12041 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hγ2 hT hex
  obtain ⟨w0, hw0⟩ := hex
  have hA2 : 0 < ‖A‖ ^ 2 := by
    by_contra h
    have h0 : ‖A‖ ^ 2 = 0 := le_antisymm (not_lt.mp h) (sq_nonneg _)
    rw [h0, div_zero] at hγ2
    linarith
  have hγA : γ * ‖A‖ ^ 2 < 1 := (lt_div_iff₀ hA2).mp hγ2
  have step : ∀ x w : H, T (A w) = A w →
      ‖A x - T (A x)‖ ^ 2 ≤ ⟪A x - T (A x), A (x - w)⟫_ℝ := by
    intro x w hw
    have h := hT.2 (A x) (A w) hw
    have e1 : T (A x) - A x = -(A x - T (A x)) := by abel
    have e2 : T (A x) - A w = A (x - w) - (A x - T (A x)) := by rw [map_sub]; abel
    rw [e1, e2, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  have hadj : ∀ (u : K) (z : H), ⟪A.adjoint u, z⟫_ℝ = ⟪u, A z⟫_ℝ := fun u z =>
    ContinuousLinearMap.adjoint_inner_left A z u
  have hfix : ∀ w : H, w - γ • A.adjoint (A w - T (A w)) = w → T (A w) = A w := by
    intro w hw
    have h1 : γ • A.adjoint (A w - T (A w)) = 0 := by
      have := sub_eq_self.mp hw
      exact this
    have h2 : A.adjoint (A w - T (A w)) = 0 := (smul_eq_zero.mp h1).resolve_left hγ.ne'
    have h3 := step w w0 hw0
    rw [← hadj, h2, inner_zero_left] at h3
    have h4 : ‖A w - T (A w)‖ = 0 := by nlinarith [norm_nonneg (A w - T (A w))]
    have h5 : A w - T (A w) = 0 := norm_eq_zero.mp h4
    exact (sub_eq_zero.mp h5).symm
  refine ⟨⟨w0, ?_⟩, ?_⟩
  · show w0 - γ • A.adjoint (A w0 - T (A w0)) = w0
    rw [hw0, sub_self, map_zero, smul_zero, sub_zero]
  · intro x w hw
    have hw' := hfix w hw
    have h3 := step x w hw'
    rw [← hadj] at h3
    show ⟪(x - γ • A.adjoint (A x - T (A x))) - x, (x - γ • A.adjoint (A x - T (A x))) - w⟫_ℝ ≤ 0
    set u := A x - T (A x) with hu
    set B := A.adjoint u with hB
    have hBn : ‖B‖ ≤ ‖A‖ * ‖u‖ := by
      have := (A.adjoint).le_opNorm u
      rwa [LinearIsometryEquiv.norm_map] at this
    have e1 : (x - γ • B) - x = -(γ • B) := by abel
    have e2 : (x - γ • B) - w = (x - w) - γ • B := by abel
    rw [e1, e2, inner_neg_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hB2 : ‖B‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg B) hBn 2
      rwa [mul_pow] at this
    have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg hγ.le hu2, mul_le_mul_of_nonneg_left hB2 (sq_nonneg γ),
      mul_le_mul_of_nonneg_left h3 hγ.le, mul_nonneg (mul_nonneg hγ.le hu2) (sub_nonneg.2 hγA.le)]
