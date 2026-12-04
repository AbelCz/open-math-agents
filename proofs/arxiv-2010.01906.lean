import OMAStatements.S_arxiv_2010_01906
import Mathlib

-- Credit: @AbelCz

open OMA.S_arxiv_2010_01906 in
theorem core {K L M W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : L ≃ₗ[K] M × W) (A : L) (D : Module.End K M) (T : Module.End K W)
    (h : ∀ x : L, e ⁅A, x⁆ = (D (e x).1, T (e x).2)) :
    centralizerInLevi e A ↔ IsUnit T := by
  rw [LinearMap.isUnit_iff_ker_eq_bot]
  constructor
  · intro hc
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have hx : e ⁅A, e.symm (0, w)⁆ = 0 := by
      rw [h]; simp [hw]
    have h0 : ⁅A, e.symm (0, w)⁆ = 0 := by
      have := congrArg e.symm hx
      simpa using this
    have := hc _ h0
    simpa using this
  · intro hk x hx
    have := h x
    rw [hx, map_zero] at this
    have h2 : T (e x).2 = 0 := (Prod.ext_iff.1 this.symm).2
    have : (e x).2 ∈ LinearMap.ker T := h2
    rw [hk] at this
    simpa using this

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N hA hAss hc hN
  refine ⟨?_, ?_, ?_⟩
  · exact core e A D (S + N) hA
  · constructor
    · intro hu
      have h1 : Commute (-N) (S + N) := (hc.neg_left).add_right (Commute.refl _ |>.neg_left)
      have := hN.neg.isUnit_add_left_of_commute hu h1
      simpa using this
    · intro hu
      exact hN.isUnit_add_left_of_commute hu hc
  · exact (core e Ass Dss S hAss).symm
