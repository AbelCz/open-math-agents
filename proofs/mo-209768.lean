import OMAStatements.S_mo_209768

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : ∀ t : ℝ, deriv (fun u : ℝ => a * u + b) t = a := by
    intro t
    have : HasDerivAt (fun u : ℝ => a * u + b) a t := by
      simpa using ((hasDerivAt_id' t).const_mul a).add_const b
    exact this.deriv
  have hd' : deriv (fun t : ℝ => a * t + b) = fun _ => a := funext hd
  refine ⟨fun x => ?_, fun s => ?_⟩
  · rw [hd']; simp
  · simp only [hd']
    have hc : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hint : ∀ x : ℝ, (∫ t in (0 : ℝ)..x, Real.sqrt (1 + a ^ 2)) = x * Real.sqrt (1 + a ^ 2) := by
      intro x; simp
    simp only [hint]
    refine ⟨s / Real.sqrt (1 + a ^ 2), by field_simp, fun y hy => ?_⟩
    field_simp
    linarith
