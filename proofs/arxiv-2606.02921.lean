import OMAStatements.S_arxiv_2606_02921

-- Problem: Syzygies of Isotropic Kalman Varieties
-- Upstream: formal-conjectures statements/arxiv-2606.02921.lean:0 (declaration OMA.S_arxiv_2606_02921.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02921.main := by
  intro V _ _ _ B hAlt hnd K
  have hrefl : B.IsRefl := hAlt.isRefl
  constructor
  · intro hK
    have hne : {S : Submodule ℂ V | B.orthogonal K ≤ S ∧ S ≤ B.orthogonal S}.Nonempty := by
      refine ⟨B.orthogonal K, le_refl _, ?_⟩
      rw [LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl]
      exact hK
    obtain ⟨S, ⟨hS1, hS2⟩, hmax⟩ := wellFounded_gt.has_min _ hne
    have hS3 : B.orthogonal S ≤ S := by
      intro x hx
      have hxS : ∀ n ∈ S, B n x = 0 := fun n hn =>
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) n hn
      have key : ∀ m : V, (∀ s ∈ S, B s m = 0) → B x m = 0 →
          m ∈ B.orthogonal (S ⊔ Submodule.span ℂ {x}) := by
        intro m h1 h2
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro n hn
        obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.mp hn
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
        show B (s + a • x) m = 0
        simp [h1 s hs, h2]
      have hT : S ⊔ Submodule.span ℂ {x} ≤ B.orthogonal (S ⊔ Submodule.span ℂ {x}) := by
        apply sup_le
        · intro m hm
          apply key m
          · intro s hs
            exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (hS2 hm)) s hs
          · exact (hAlt.eq_iff).mp (hxS m hm)
        · rw [Submodule.span_singleton_le_iff_mem]
          exact key x hxS (hAlt.self_eq_zero x)
      have hnot := hmax (S ⊔ Submodule.span ℂ {x}) ⟨le_trans hS1 le_sup_left, hT⟩
      have heq : S = S ⊔ Submodule.span ℂ {x} := by
        by_contra hne'
        exact hnot (lt_of_le_of_ne le_sup_left hne')
      rw [heq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    refine ⟨S, ?_, le_antisymm hS2 hS3⟩
    calc S ≤ B.orthogonal S := hS2
      _ ≤ B.orthogonal (B.orthogonal K) := LinearMap.BilinForm.orthogonal_le hS1
      _ = K := LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl K
  · rintro ⟨S, hSK, hS⟩
    calc B.orthogonal K ≤ B.orthogonal S := LinearMap.BilinForm.orthogonal_le hSK
      _ = S := hS.symm
      _ ≤ K := hSK
