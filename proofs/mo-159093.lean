import OMAStatements.S_mo_159093
import Mathlib

-- Problem: Weak convergence in the space of Lipschitz Functions
-- Upstream: formal-conjectures statements/mo-159093.lean:0 (declaration OMA.S_mo_159093.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  intro K fs f hL hT
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  refine ⟨?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h1 : Filter.Tendsto (fun n => dist (fs n x) (fs n y)) Filter.atTop (nhds (dist (f x) (f y))) :=
      (hT x hx).dist (hT y hy)
    refine le_of_tendsto h1 (Filter.Eventually.of_forall fun n => ?_)
    exact (hL n).1.dist_le_mul x hx y hy
  · have := hT 0 h0
    simp only [(hL _).2] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
