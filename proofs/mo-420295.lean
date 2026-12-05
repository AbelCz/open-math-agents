import OMAStatements.S_mo_420295

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hx
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hs k (Ext.mk₀ φ) (n₁ := 1) (by rfl) hx
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective s.X₂ k).2 x₂
    refine ⟨ψ, ?_⟩
    rw [Ext.mk₀_comp_mk₀] at hx₂
    exact (Ext.mk₀_bijective s.X₁ k).1 hx₂
  · rintro ⟨ψ, hψ⟩
    have : Ext.mk₀ φ = (Ext.mk₀ s.f).comp (Ext.mk₀ ψ) (zero_add 0) := by
      rw [Ext.mk₀_comp_mk₀, hψ]
    rw [this]
    exact ShortComplex.ShortExact.extClass_comp_assoc hs _
  · intro ψ₀ h₀ ψ h₁
    have hz : s.f ≫ (ψ - ψ₀) = 0 := by
      rw [Preadditive.comp_sub, h₀, h₁, sub_self]
    obtain ⟨θ, hθ⟩ := CokernelCofork.IsColimit.desc' hs.gIsCokernel (ψ - ψ₀) hz
    haveI := hs.epi_g
    refine ⟨θ, ?_, ?_⟩
    · show ψ = ψ₀ + s.g ≫ θ
      have : s.g ≫ θ = ψ - ψ₀ := by simpa using hθ
      rw [this]; abel
    · intro θ' hθ'
      have : s.g ≫ θ' = s.g ≫ θ := by
        have h1 : s.g ≫ θ' = ψ - ψ₀ := by rw [hθ']; abel
        have h2 : s.g ≫ θ = ψ - ψ₀ := by simpa using hθ
        rw [h1, h2]
      exact (cancel_epi s.g).1 this
