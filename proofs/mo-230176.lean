import OMAStatements.S_mo_230176

-- Problem: To determine if a 2 variable symmetric function is addition formula of one variable function or not?
-- Upstream: formal-conjectures statements/mo-230176.lean:0 (declaration OMA.S_mo_230176.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open OMA.S_mo_230176

def Son44Syn (G : AddCommGroup ℝ) : Type := ℝ

instance son44_inst (G : AddCommGroup ℝ) : AddCommGroup (Son44Syn G) := G

theorem son44_fwd (U : ℝ → ℝ → ℝ) (h : ∃ f : ℝ ≃ ℝ, ∀ x y : ℝ, f (x + y) = U (f x) (f y)) :
    ∃ G : AddCommGroup ℝ,
      (∀ x y, G.add x y = U x y) ∧
      Nonempty (@Module ℚ ℝ (inferInstance : Semiring ℚ) G.toAddCommMonoid) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨Equiv.addCommGroup f.symm, ?_, ⟨Equiv.module ℚ f.symm⟩⟩
  intro x y
  show f (f.symm x + f.symm y) = U x y
  rw [hf]; simp

theorem son44_aux (V : Type) [AddCommGroup V] [Module ℚ V]
    (hcard : Cardinal.mk V = Cardinal.continuum) : Nonempty (ℝ ≃ₗ[ℚ] V) := by
  have hrank : Module.rank ℚ V = Cardinal.continuum := by
    rw [Module.Free.rank_eq_mk_of_infinite_lt ℚ V]
    · exact hcard
    · rw [hcard, Cardinal.mk_eq_aleph0 ℚ]
      simpa using Cardinal.aleph0_lt_continuum
  rw [Module.nonempty_linearEquiv_iff_rank_eq, hrank, Real.rank_rat_real]

theorem son44_bwd (U : ℝ → ℝ → ℝ)
    (h : ∃ G : AddCommGroup ℝ,
      (∀ x y, G.add x y = U x y) ∧
      Nonempty (@Module ℚ ℝ (inferInstance : Semiring ℚ) G.toAddCommMonoid)) :
    ∃ f : ℝ ≃ ℝ, ∀ x y : ℝ, f (x + y) = U (f x) (f y) := by
  obtain ⟨G, hG, hm'⟩ := h
  let hm : Module ℚ (Son44Syn G) := hm'.some
  obtain ⟨e⟩ := @son44_aux (Son44Syn G) _ hm (by exact Cardinal.mk_real)
  refine ⟨e.toEquiv, fun x y => ?_⟩
  have h1 : e (x + y) = e x + e y := map_add e x y
  show e (x + y) = U (e x) (e y)
  rw [h1]
  exact hG (e x) (e y)

theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by
  intro U
  exact ⟨son44_fwd U, son44_bwd U⟩
