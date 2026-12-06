import OMAStatements.S_arxiv_2610_35319

-- Problem: Quadratic Returns for a Moving Water Tank: An Explicit Right Inverse and a Sylvester Representation
-- Upstream: formal-conjectures statements/arxiv-2610.35319.lean:0 (declaration OMA.S_arxiv_2610_35319.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS hrel
  have h1 := hS.clm_apply hu
  have h2 := hv.add h1
  refine HasDerivAt.congr_deriv h2 ?_
  have h3 := congrArg (fun T : E →L[ℝ] F => T (u t)) hrel
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    neg_apply] at h3
  have key : Sdot (u t) + S t (A (u t)) = D (S t (u t)) - C (u t) := by
    rw [sub_eq_iff_eq_add] at h3
    rw [h3]; abel
  rw [map_add D, map_add (S t)]
  linear_combination (norm := module) key


