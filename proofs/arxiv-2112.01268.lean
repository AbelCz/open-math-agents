import OMAStatements.S_arxiv_2112_01268

-- Problem: On Parabolic Subgroups of Symplectic Reflection Groups
-- Upstream: formal-conjectures statements/arxiv-2112.01268.lean:0 (declaration OMA.S_arxiv_2112_01268.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main := by
  intro H V _ _ _ _ _ ρ ω hAlt hND hinv U W
  letI : Invertible (Fintype.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hrefl := hAlt.isRefl
  have hformula : ∀ x, Representation.averageMap ρ x = (⅟(Fintype.card H : ℂ)) • ∑ g, ρ g x := by
    intro x
    simp [Representation.averageMap, GroupAlgebra.average, map_sum, Representation.asAlgebraHom_of]
  have hUfix : ∀ u ∈ U, ∀ g, ρ g u = u := fun u hu g => hu g
  have hcompl : IsCompl U (LinearMap.ker (Representation.averageMap ρ)) :=
    (Representation.isProj_averageMap ρ).isCompl
  have hK : ∀ u ∈ U, ∀ k ∈ LinearMap.ker (Representation.averageMap ρ), ω u k = 0 := by
    intro u hu x hx
    have h1 : ∀ g, ω u (ρ g x) = ω u x := fun g => by
      have := hinv g u x
      rwa [hUfix u hu g] at this
    have h0 : Representation.averageMap ρ x = 0 := hx
    have h2 : ω u (Representation.averageMap ρ x) = ω u x := by
      rw [hformula, map_smul, map_sum, Finset.sum_congr rfl (fun g _ => h1 g), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, invOf_mul_self, one_mul]
    rw [h0, map_zero] at h2
    exact h2.symm
  have hKW : ∀ x ∈ LinearMap.ker (Representation.averageMap ρ), x ∈ W := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    exact hK u hu x hx
  have hWK : W ≤ LinearMap.ker (Representation.averageMap ρ) := by
    intro x hx
    have hx' : x ∈ U ⊔ LinearMap.ker (Representation.averageMap ρ) := by
      rw [hcompl.sup_eq_top]; trivial
    obtain ⟨u, hu, k, hk, rfl⟩ := Submodule.mem_sup.1 hx'
    have huW : u ∈ W := by
      have := W.sub_mem hx (hKW k hk)
      simpa using this
    have hu0 : u = 0 := by
      apply hND.1 u
      intro v
      have hv : v ∈ U ⊔ LinearMap.ker (Representation.averageMap ρ) := by
        rw [hcompl.sup_eq_top]; trivial
      obtain ⟨u', hu', k', hk', rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add]
      have e1 : ω u u' = 0 := by
        have := (LinearMap.BilinForm.mem_orthogonal_iff.1 huW) u' hu'
        exact hrefl _ _ this
      rw [e1, hK u hu k' hk', add_zero]
    rw [hu0, zero_add]
    exact hk
  have hWeq : W = LinearMap.ker (Representation.averageMap ρ) := le_antisymm hWK hKW
  have hcW : IsCompl U W := hWeq ▸ hcompl
  refine ⟨?_, ?_, hcW, ?_, ?_⟩
  · exact (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hrefl).2 hcW
  · refine (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hrefl).2 ?_
    have : ω.orthogonal W = U := LinearMap.BilinForm.orthogonal_orthogonal hND hrefl U
    rw [this]
    exact hcW.symm
  · intro g x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    have h0 : ω u x = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hx) u hu
    show ω u (ρ g x) = 0
    have := hinv g u x
    rwa [hUfix u hu g, h0] at this
  · intro W' hW' hinvW'
    have hW'ker : ∀ x ∈ W', Representation.averageMap ρ x = 0 := by
      intro x hx
      have hmem : Representation.averageMap ρ x ∈ W' := by
        rw [hformula]
        exact W'.smul_mem _ (W'.sum_mem (fun g _ => hinvW' g x hx))
      have hU' : Representation.averageMap ρ x ∈ U := Representation.averageMap_invariant ρ x
      have : Representation.averageMap ρ x ∈ U ⊓ W' := ⟨hU', hmem⟩
      rw [hW'.inf_eq_bot] at this
      simpa using this
    apply le_antisymm
    · intro x hx
      rw [hWeq]
      exact hW'ker x hx
    · intro x hx
      rw [hWeq] at hx
      have hx' : x ∈ U ⊔ W' := by rw [hW'.sup_eq_top]; trivial
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hx'
      have h1 : Representation.averageMap ρ (u + w) = 0 := hx
      rw [map_add, hW'ker w hw, add_zero, Representation.averageMap_id ρ u hu] at h1
      rw [h1, zero_add]
      exact hw


