import OMAStatements.S_mo_310754

-- Problem: Convergence Based on Recurrence Relation
-- Upstream: formal-conjectures statements/mo-310754.lean:0 (declaration OMA.S_mo_310754.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα0 hα1 hX0 hX1 hrec ⟨k, hk⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := by
    rcases k with _ | m
    · rw [hX0] at hk; norm_num at hk
    · exact ⟨m, rfl⟩
  have key : ∀ j : ℕ, X (m + 1 + j) ^ 2 = 4 * α ^ j ∧ X (m + 1 + j + 1) ^ 2 = 4 * α ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp [hk]; norm_num, ?_⟩
      have h := hrec m
      have e : m + 2 = m + 1 + 0 + 1 := by omega
      rw [← e] at *
      rw [h]
      have h2 : (2 - X (m + 1)) = 0 := by rw [hk]; norm_num
      rw [show X (m + 1) = 2 from hk]
      simp only [sub_self, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
      rw [Real.sq_sqrt (by positivity)]
      ring
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih
      have h2' : X (m + 1 + (j + 1)) ^ 2 = 4 * α ^ (j + 1) := h2
      refine ⟨h2', ?_⟩
      have h := hrec (m + 1 + j)
      have e1 : m + 1 + j + 2 = m + 1 + (j + 1) + 1 := by omega
      have e2 : m + 1 + j + 1 = m + 1 + (j + 1) := by omega
      rw [e1, e2] at h
      rw [h]
      have e3 : m + 1 + (j + 1) = m + 1 + j + 1 := by omega
      have hz : X (m + 1 + (j + 1)) ^ 2 - α * X (m + 1 + j) ^ 2 = 0 := by
        rw [h2', h1]; ring
      rw [hz]
      have hpos : 0 < X (m + 1 + (j + 1)) ^ 2 := by rw [h2']; positivity
      have : α * X (m + 1 + (j + 1)) ^ 2 + 0 * (2 - X (m + 1 + (j + 1))) ^ 2 / X (m + 1 + (j + 1)) ^ 2
          = 4 * α ^ (j + 1 + 1) := by
        rw [h2']; ring
      rw [this, Real.sq_sqrt (by positivity)]
  have hlim : Filter.Tendsto (fun j : ℕ => X (m + 1 + j)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h : ∀ j, |X (m + 1 + j)| = Real.sqrt (4 * α ^ j) := by
      intro j
      rw [← (key j).1, Real.sqrt_sq_eq_abs]
    have hfun : (fun j : ℕ => |X (m + 1 + j)|) = fun j : ℕ => Real.sqrt (4 * α ^ j) := funext h
    show Filter.Tendsto (fun j : ℕ => |X (m + 1 + j)|) Filter.atTop (nhds 0)
    rw [hfun]
    have h0 : Filter.Tendsto (fun j : ℕ => 4 * α ^ j) Filter.atTop (nhds (4 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).const_mul 4
    have := (Real.continuous_sqrt.tendsto _).comp h0
    rw [mul_zero, Real.sqrt_zero] at this
    exact this
  have : Filter.Tendsto (fun j : ℕ => X (j + (m + 1))) Filter.atTop (nhds 0) := by
    simpa [add_comm] using hlim
  exact (Filter.tendsto_add_atTop_iff_nat (m + 1)).1 this
