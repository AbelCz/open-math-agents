import OMAStatements.S_mo_402557

-- Problem: Axiomatizability of image of functor
-- Upstream: formal-conjectures statements/mo-402557.lean:0 (declaration OMA.S_mo_402557.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open CategoryTheory FirstOrder FirstOrder.Language OMA.S_mo_402557

universe u v w u' v' w'

theorem OMA.solution : type_of% @OMA.S_mo_402557.main := by
  intro σ τ S T C D F
  constructor
  · rintro ⟨Γ, hΓ⟩ U M hM
    have hmem : ∀ A, (F.obj A).model ⊨ Γ := by
      intro A
      have : F.obj A ∈ Set.range F.obj := ⟨A, rfl⟩
      rw [hΓ] at this
      exact this
    have hP : (Filter.Product (U : Filter (Models S C))
        (fun A => (F.obj A).model)) ⊨ Γ := by
      rw [Theory.model_iff]
      intro φ hφ
      rw [Ultraproduct.sentence_realize]
      exact Filter.Eventually.of_forall fun A => (Theory.model_iff _).mp (hmem A) φ hφ
    have hMΓ : M.model ⊨ Γ := by
      rw [Theory.model_iff]
      intro φ hφ
      exact (elementarilyEquivalent_iff.mp hM φ).mp ((Theory.model_iff _).mp hP φ hφ)
    rw [hΓ]
    exact hMΓ
  · intro hyp
    classical
    refine ⟨{φ : τ.Sentence | ∀ A : Models S C, (F.obj A).model ⊨ φ}, ?_⟩
    ext M
    constructor
    · rintro ⟨A, rfl⟩
      rw [Set.mem_setOf_eq, Theory.model_iff]
      intro φ hφ
      exact hφ A
    · intro hM
      rw [Set.mem_setOf_eq, Theory.model_iff] at hM
      -- the sentences true in M
      set Th : Set τ.Sentence := {φ | M.model ⊨ φ} with hTh
      let E : τ.Sentence → Set (Models S C) := fun φ => {A | (F.obj A).model ⊨ φ}
      have hne : ∀ φ ∈ Th, (E φ).Nonempty := by
        intro φ hφ
        by_contra hcon
        rw [Set.not_nonempty_iff_eq_empty] at hcon
        have : (∼φ) ∈ {φ : τ.Sentence | ∀ A : Models S C, (F.obj A).model ⊨ φ} := by
          intro A
          have hA : A ∉ E φ := by rw [hcon]; exact Set.notMem_empty A
          simpa [E] using hA
        have h2 := hM (∼φ) this
        have h3 : M.model ⊨ φ := hφ
        exact h2 h3
      have htop : (⊤ : τ.Sentence) ∈ Th := by
        show M.model ⊨ (⊤ : τ.Sentence)
        simp [Sentence.Realize, Formula.Realize]
      have : Nonempty Th := ⟨⟨⊤, htop⟩⟩
      let 𝓕 : Filter (Models S C) := ⨅ φ : Th, Filter.principal (E φ.1)
      have hdir : Directed (· ≥ ·) (fun φ : Th => Filter.principal (E φ.1)) := by
        intro φ ψ
        refine ⟨⟨φ.1 ⊓ ψ.1, ?_⟩, ?_, ?_⟩
        · show M.model ⊨ (φ.1 ⊓ ψ.1)
          have h1 : M.model ⊨ φ.1 := φ.2
          have h2 : M.model ⊨ ψ.1 := ψ.2
          simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf] at h1 h2 ⊢
          exact ⟨h1, h2⟩
        · show Filter.principal (E (φ.1 ⊓ ψ.1)) ≤ Filter.principal (E φ.1)
          rw [Filter.principal_mono]
          intro A hA
          simp only [E, Set.mem_setOf_eq, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf] at hA ⊢
          exact hA.1
        · show Filter.principal (E (φ.1 ⊓ ψ.1)) ≤ Filter.principal (E ψ.1)
          rw [Filter.principal_mono]
          intro A hA
          simp only [E, Set.mem_setOf_eq, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf] at hA ⊢
          exact hA.2
      obtain ⟨A0, _⟩ := hne ⊤ htop
      have : Nonempty (Models S C) := ⟨A0⟩
      have : 𝓕.NeBot := Filter.iInf_neBot_of_directed hdir fun φ =>
        Filter.principal_neBot_iff.mpr (hne _ φ.2)
      let V : Ultrafilter (Models S C) := Ultrafilter.of 𝓕
      have hVmem : ∀ φ ∈ Th, E φ ∈ V := by
        intro φ hφ
        have h1 : 𝓕 ≤ Filter.principal (E φ) := iInf_le (fun φ : Th => Filter.principal (E φ.1)) ⟨φ, hφ⟩
        exact Ultrafilter.of_le 𝓕 (h1 (Filter.mem_principal_self _))
      have hEq : (Filter.Product (V : Filter (Models S C))
          (fun A => (F.obj A).model)) ≅[τ] M.model := by
        rw [elementarilyEquivalent_iff]
        intro φ
        rw [Ultraproduct.sentence_realize]
        constructor
        · intro h
          by_contra hn
          have hnφ : (∼φ) ∈ Th := hn
          have h2 : E (∼φ) ∈ V := hVmem _ hnφ
          have h3 : ({A | (F.obj A).model ⊨ φ} ∩ E (∼φ)) ∈ V := Filter.inter_mem h h2
          obtain ⟨A, hA1, hA2⟩ := Filter.nonempty_of_mem h3 
          exact hA2 hA1
        · intro h
          exact Filter.mem_of_superset (hVmem φ h) (fun A hA => hA)
      exact hyp V M hEq
