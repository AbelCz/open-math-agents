import OMAStatements.S_arxiv_1809_08921

-- Problem: Almost Global Homotopy Theory
-- Upstream: formal-conjectures statements/arxiv-1809.08921.lean:0 (declaration OMA.S_arxiv_1809_08921.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08921.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ _ _ ρ τ _ _ _ _
  constructor
  · rintro ⟨f, f', u, u', hff, hff', huu, huu', h1, h2⟩
    let e : G ≃ₜ* H :=
      { toFun := u'
        invFun := u
        left_inv := huu
        right_inv := huu'
        map_mul' := u'.map_mul
        continuous_toFun := u'.continuous
        continuous_invFun := u.continuous }
    let F : V ≃ₗᵢ[ℝ] W :=
      { toLinearEquiv := { f.toLinearMap with invFun := f', left_inv := hff, right_inv := hff' }
        norm_map' := f.norm_map }
    refine ⟨e, F, fun g v => ?_⟩
    have := h1 (u' g) v
    have hg : u (u' g) = g := huu g
    rw [hg] at this
    exact this
  · rintro ⟨u, F, h⟩
    refine ⟨F.toLinearIsometry, F.symm.toLinearIsometry,
      ⟨u.symm.toMulEquiv.toMonoidHom, u.symm.continuous_toFun⟩,
      ⟨u.toMulEquiv.toMonoidHom, u.continuous_toFun⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; exact F.symm_apply_apply x
    · intro x; exact F.apply_symm_apply x
    · intro x; exact u.symm_apply_apply x
    · intro x; exact u.apply_symm_apply x
    · intro k v
      have := h (u.symm k) v
      rw [ContinuousMulEquiv.apply_symm_apply] at this
      exact this
    · intro g w
      have := h g (F.symm w)
      simp only [LinearIsometryEquiv.coe_toLinearIsometry]
      show F.symm (τ (u g) w) = ρ g (F.symm w)
      rw [LinearIsometryEquiv.apply_symm_apply] at this
      rw [← this]
      simp
