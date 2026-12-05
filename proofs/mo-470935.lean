import OMAStatements.S_mo_470935

-- Problem: Categorification of a vector space such that a functor between these is a linear map?
-- Upstream: formal-conjectures statements/mo-470935.lean:0 (declaration OMA.S_mo_470935.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory TrivSqZeroExt OMA.S_mo_470935 in
theorem OMA.solution : type_of% @OMA.S_mo_470935.main := by
  intro k _ V _ _ W _ _ F
  have hsymm : ∀ {f : V →ₗ[k] W}, (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm
      (encodedFunctor f) = (TrivSqZeroExt.map f).toMonoidHom := by
    intro f
    exact Equiv.symm_apply_apply _ _
  constructor
  · intro hF
    obtain ⟨hadd, halg, hfst⟩ := hF
    set g := (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm F with hg
    have hinr_fst : ∀ v : V, (g (inr v)).fst = 0 := fun v => by rw [hfst]; simp
    have hinl : ∀ r : k, g (inl r) = inl r := fun r => by
      have := halg r
      simpa [algebraMap_eq_inl] using this
    have hdecomp : ∀ x : TrivSqZeroExt k V, g x = inl x.fst + inr (g (inr x.snd)).snd := by
      intro x
      have h1 : x = inl x.fst + inr x.snd := (inl_fst_add_inr_snd_eq x).symm
      conv_lhs => rw [h1]
      rw [hadd, hinl]
      congr 1
      ext
      · simp [hinr_fst]
      · simp
    let f : V →ₗ[k] W :=
      { toFun := fun v => (g (inr v)).snd
        map_add' := by
          intro v w
          have := hadd (inr v) (inr w)
          rw [← inr_add] at this
          have h2 := congrArg TrivSqZeroExt.snd this
          simpa using h2
        map_smul' := by
          intro r v
          have h1 : (inr (r • v) : TrivSqZeroExt k V) = inl r * inr v := (inl_mul_inr r v).symm
          have h2 : g (inr (r • v)) = inl r * g (inr v) := by
            rw [h1, map_mul, hinl]
          have h3 := congrArg TrivSqZeroExt.snd h2
          simpa [snd_mul] using h3 }
    have hFg : encodedFunctor f = F := by
      have : (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm (encodedFunctor f) = g := by
        rw [hsymm]
        ext x
        · simp [hfst]
        · rw [hdecomp x]; simp [f]
      exact (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm.injective (this.trans hg)
    refine ⟨f, hFg, ?_⟩
    intro f' hf'
    have h1 := hsymm (f := f')
    rw [hf'] at h1
    ext v
    have := congrArg (fun m => (m (inr v)).snd) h1
    simpa [f] using this.symm
  · rintro ⟨f, rfl, -⟩
    unfold preservesStructure
    simp only [hsymm]
    refine ⟨?_, ?_, ?_⟩
    · intro x y; exact map_add (TrivSqZeroExt.map f) x y
    · intro r; exact (TrivSqZeroExt.map f).commutes r
    · intro x; simp
