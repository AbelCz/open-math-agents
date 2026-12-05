import OMAStatements.S_mo_240379

-- Problem: Regular sequence, and projective dimension
-- Upstream: formal-conjectures statements/mo-240379.lean:0 (declaration OMA.S_mo_240379.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory OMA.S_mo_240379 in
open CategoryTheory OMA.S_mo_240379 in
theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J hIJ n
  let f : (J.map (Ideal.Quotient.mk I)) →ₗ[R] (R ⧸ I) :=
    (Submodule.subtype (J.map (Ideal.Quotient.mk I))).restrictScalars R
  let g : (R ⧸ I) →ₗ[R] (R ⧸ J) := Submodule.mapQ I J LinearMap.id (by simpa using hIJ)
  have hg : ∀ r : R, g (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := fun r => rfl
  have hmem : ∀ z : R ⧸ I, z ∈ J.map (Ideal.Quotient.mk I) ↔ ∃ y ∈ J, Ideal.Quotient.mk I y = z :=
    fun z => Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective
  have hcomp : ∀ x, g (f x) = 0 := by
    intro x
    obtain ⟨y, hy, hyx⟩ := (hmem _).1 x.2
    show g x.1 = 0
    rw [← hyx, hg]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 hy
  let S : ShortComplex (ModuleCat R) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext x
      exact hcomp x)
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x₂ hx₂
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      have hr : r ∈ J := by
        have : g (Ideal.Quotient.mk I r) = 0 := hx₂
        rw [hg] at this
        exact Ideal.Quotient.eq_zero_iff_mem.1 this
      exact ⟨⟨Ideal.Quotient.mk I r, (hmem _).2 ⟨r, hr, rfl⟩⟩, rfl⟩
    · exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
    · refine (ModuleCat.epi_iff_surjective _).2 ?_
      intro z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk I r, rfl⟩
  refine ⟨fun h2 h3 => ?_, fun h2 h1 => ?_, fun h1 h3 => ?_⟩
  · exact hS.hasProjectiveDimensionLT_X₁ (n + 1) h2 h3
  · exact hS.hasProjectiveDimensionLT_X₃ (n + 1) h1 h2
  · exact hS.hasProjectiveDimensionLT_X₂ (n + 1) h1 h3
