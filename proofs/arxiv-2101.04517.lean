import OMAStatements.S_arxiv_2101_04517

open OMA.S_arxiv_2101_04517 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main := by
  intro V E _ _ src dst gain p S
  let T : (Option V → ℚ) →ₗ[ℚ] (Option V → ℚ) :=
    { toFun := fun x o => match o with
        | none => x none
        | some v => x (some v) - p v * x none
      map_add' := by
        intro x y; funext o; cases o <;> simp; ring
      map_smul' := by
        intro c x; funext o; cases o <;> simp; ring }
  have hT : Function.Surjective T := by
    intro y
    refine ⟨fun o => match o with
      | none => y none
      | some v => y (some v) + p v * y none, ?_⟩
    funext o
    cases o <;> simp [T]
  have hN : liftNormal src dst (fun e => -p (src e) + gain e + p (dst e)) =
      (LinearMap.lcomp ℚ ℚ T) ∘ (liftNormal src dst gain) := by
    funext o
    cases o with
    | none =>
      refine LinearMap.ext fun x => ?_
      simp [liftNormal, liftCoordinate, T]
    | some e =>
      refine LinearMap.ext fun x => ?_
      simp [liftNormal, liftCoordinate, T]
      ring
  have hker : LinearMap.ker (LinearMap.lcomp ℚ ℚ T) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro g h hgh
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hT y
    have := congrArg (fun f : (Option V → ℚ) →ₗ[ℚ] ℚ => f x) hgh
    simpa using this
  rw [hN]
  unfold LinearIndepOn
  exact (LinearMap.linearIndependent_iff (LinearMap.lcomp ℚ ℚ T) hker).symm
