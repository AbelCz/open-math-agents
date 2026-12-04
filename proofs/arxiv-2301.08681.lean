import OMAStatements.S_arxiv_2301_08681
import Mathlib

open CategoryTheory

open OMA.S_arxiv_2301_08681 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681.main := by
  intro Λ _ S hS hA hC h13 h31 hns
  haveI := hS.mono_f
  haveI := hS.epi_g
  have hE := hS.exact
  refine ⟨?_, ?_⟩
  · intro hZ
    apply hA.1
    rw [Limits.IsZero.iff_id_eq_zero]
    have : 𝟙 S.X₁ ≫ S.f = 0 ≫ S.f := hZ.eq_of_tgt _ _
    exact (cancel_mono S.f).mp this
  · intro φ
    have hα0 : (S.f ≫ φ) ≫ S.g = 0 := h13 _
    let α : S.X₁ ⟶ S.X₁ := hE.lift (S.f ≫ φ) hα0
    have hα : α ≫ S.f = S.f ≫ φ := hE.lift_f _ _
    have hγ0 : S.f ≫ (φ ≫ S.g) = 0 := by rw [← Category.assoc]; exact hα0
    let γ : S.X₃ ⟶ S.X₃ := hE.desc (φ ≫ S.g) hγ0
    have hγ : S.g ≫ γ = φ ≫ S.g := hE.g_desc _ _
    rcases hA.2 α with hα' | hαiso
    · -- α = 0
      have hfφ : S.f ≫ φ = 0 := by rw [← hα, hα', Limits.zero_comp]
      let ψ : S.X₃ ⟶ S.X₂ := hE.desc φ hfφ
      have hψ : S.g ≫ ψ = φ := hE.g_desc _ _
      have hψg : ψ ≫ S.g = γ := by
        rw [← cancel_epi S.g, ← Category.assoc, hψ, hγ]
      rcases hC.2 γ with hγ' | hγiso
      · left
        have h0 : ψ ≫ S.g = 0 := by rw [hψg, hγ']
        have hδ : hE.lift ψ h0 ≫ S.f = ψ := hE.lift_f _ _
        rw [h31 (hE.lift ψ h0), Limits.zero_comp] at hδ
        rw [← hψ, ← hδ, Limits.comp_zero]
      · exfalso
        apply hns
        refine ⟨inv γ ≫ ψ, ?_⟩
        rw [Category.assoc, hψg, IsIso.inv_hom_id]
    · rcases hC.2 γ with hγ' | hγiso
      · exfalso
        have h0 : φ ≫ S.g = 0 := by rw [← hγ, hγ', Limits.comp_zero]
        let ρ : S.X₂ ⟶ S.X₁ := hE.lift φ h0
        have hρ : ρ ≫ S.f = φ := hE.lift_f _ _
        have hfρ : S.f ≫ ρ = α := by
          rw [← cancel_mono S.f, Category.assoc, hρ, hα]
        let r : S.X₂ ⟶ S.X₁ := ρ ≫ inv α
        have hr : S.f ≫ r = 𝟙 _ := by
          show S.f ≫ ρ ≫ inv α = 𝟙 _
          rw [← Category.assoc, hfρ, IsIso.hom_inv_id]
        have hk : S.f ≫ (𝟙 S.X₂ - r ≫ S.f) = 0 := by
          rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr, Category.id_comp,
            sub_self]
        apply hns
        refine ⟨hE.desc _ hk, ?_⟩
        rw [← cancel_epi S.g, ← Category.assoc, hE.g_desc, Preadditive.sub_comp,
          Category.id_comp, Category.assoc, S.zero, Limits.comp_zero, sub_zero, Category.comp_id]
      · right
        haveI : Mono φ := by
          apply Preadditive.mono_of_cancel_zero
          intro Z k hk
          have h1 : (k ≫ S.g) ≫ γ = 0 := by
            rw [Category.assoc, hγ, ← Category.assoc, hk, Limits.zero_comp]
          have h2 : k ≫ S.g = 0 := by
            have := congrArg (fun z => z ≫ inv γ) h1
            simpa using this
          have h3 : hE.lift k h2 ≫ S.f = k := hE.lift_f _ _
          have h4 : (hE.lift k h2 ≫ α) ≫ S.f = 0 := by
            rw [Category.assoc, hα, ← Category.assoc, h3, hk]
          have h5 : hE.lift k h2 ≫ α = 0 := by
            rw [← cancel_mono S.f, h4, Limits.zero_comp]
          have h6 : hE.lift k h2 = 0 := by
            have := congrArg (fun z => z ≫ inv α) h5
            simpa using this
          rw [← h3, h6, Limits.zero_comp]
        haveI : Epi φ := by
          apply Preadditive.epi_of_cancel_zero
          intro Z k hk
          have h1 : α ≫ (S.f ≫ k) = 0 := by
            rw [← Category.assoc, hα, Category.assoc, hk, Limits.comp_zero]
          have h2 : S.f ≫ k = 0 := by
            have := congrArg (fun z => inv α ≫ z) h1
            simpa using this
          have h3 : S.g ≫ hE.desc k h2 = k := hE.g_desc _ _
          have h4 : S.g ≫ (γ ≫ hE.desc k h2) = 0 := by
            rw [← Category.assoc, hγ, Category.assoc, h3, hk]
          have h5 : γ ≫ hE.desc k h2 = 0 := by
            rw [← cancel_epi S.g, h4, Limits.comp_zero]
          have h6 : hE.desc k h2 = 0 := by
            have := congrArg (fun z => inv γ ≫ z) h5
            simpa using this
          rw [← h3, h6, Limits.comp_zero]
        exact isIso_of_mono_of_epi φ
