import OMAStatements.S_mo_503899

-- Problem: When do θ-commuting CP maps preserve the Osterwalder–Schrader reflection positivity cone?
-- Upstream: formal-conjectures statements/mo-503899.lean:0 (declaration OMA.S_mo_503899.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_503899.main := by
  intro A _ _ _ θ L hθ ι _ K w hc hL hθK hw hsum x hx
  classical
  unfold OMA.S_mo_503899.reflectionCone at hx ⊢
  set M : AddSubmonoid A := AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z} with hM
  let Φ : A → A := fun y => ∑ i, w i • K i y
  have hΦc : Continuous Φ := by
    apply continuous_finset_sum
    intro i _
    exact (hc i).const_smul (w i)
  have hadd : ∀ y z, Φ (y + z) = Φ y + Φ z := by
    intro y z
    simp [Φ, smul_add, Finset.sum_add_distrib]
  have hzero : Φ 0 = 0 := by simp [Φ]
  have hS : ∀ y ∈ M, Φ y ∈ M := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      have : Φ (θ z * z) = ∑ i, θ (Real.sqrt (w i) • K i z) * (Real.sqrt (w i) • K i z) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, hθK i z hz, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          Real.mul_self_sqrt (hw i)]
      show Φ (θ z * z) ∈ M
      rw [this]
      refine AddSubmonoid.sum_mem _ (fun i _ => ?_)
      exact AddSubmonoid.subset_closure ⟨_, Subalgebra.smul_mem L (hL i z hz) _, rfl⟩
    | zero => rw [hzero]; exact M.zero_mem
    | add y z _ _ hy hz => rw [hadd]; exact M.add_mem hy hz
  have h1 : Φ '' closure (M : Set A) ⊆ closure (Φ '' (M : Set A)) :=
    image_closure_subset_closure_image hΦc
  have h2 : closure (Φ '' (M : Set A)) ⊆ closure (M : Set A) := by
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨y, hy, rfl⟩
    exact subset_closure (hS y hy)
  exact h2 (h1 ⟨x, hx, rfl⟩)
