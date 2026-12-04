import OMAStatements.S_mo_130149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_130149.main := by
  intro X _ _ Y hY hne q r hr hq
  let p : SeminormFamily ℝ X Unit := fun _ => q
  letI : TopologicalSpace X := p.moduleFilterBasis.topology
  have hp : WithSeminorms p := ⟨rfl⟩
  haveI := hp.topologicalAddGroup
  haveI := hp.continuousSMul
  have hcont : Continuous q := hp.continuous_seminorm ()
  have hopen : IsOpen {x : X | q x < r} := isOpen_lt hcont continuous_const
  have hconv : Convex ℝ {x : X | q x < r} := by
    have := q.convex_ball 0 r
    rwa [Seminorm.ball_zero_eq] at this
  have hdisj : Disjoint {x : X | q x < r} Y := by
    rw [Set.disjoint_left]
    intro x hx hxY
    exact absurd (hq x hxY) (not_le.mpr hx)
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_open hconv hopen hY hdisj
  have hu : 0 < u := by
    have := hf1 0 (by simpa using hr)
    simpa using this
  obtain ⟨y0, hy0⟩ := hne
  refine ⟨f.toLinearMap, ?_, fun y hy => ?_⟩
  · intro h0
    have := hf2 y0 hy0
    have e : f y0 = 0 := by
      have := congrArg (fun g : X →ₗ[ℝ] ℝ => g y0) h0
      simpa using this
    linarith
  · have := hf2 y hy
    show 0 ≤ f y
    linarith
