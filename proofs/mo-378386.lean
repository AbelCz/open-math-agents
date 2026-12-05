import OMAStatements.S_mo_378386

-- Problem: What is the definition of this function?
-- Upstream: formal-conjectures statements/mo-378386.lean:0 (declaration OMA.S_mo_378386.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open OMA.S_mo_378386
open scoped ContDiff

noncomputable def son44_dv (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) :
    Module.End ℝ (smoothFunctions E) where
  toFun f := ⟨fun x => fderiv ℝ f.val x w, by
    have hf : ContDiff ℝ ∞ f.val := f.2
    have h1 : ContDiff ℝ ∞ (fderiv ℝ f.val) := hf.fderiv_right (by simp)
    exact h1.clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    have hf : ContDiff ℝ ∞ f.val := f.2
    have hg : ContDiff ℝ ∞ g.val := g.2
    have := fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
    simp only [Submodule.coe_add, Pi.add_apply]
    show fderiv ℝ (f.val + g.val) x w = _
    rw [this]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    simp only [RingHom.id_apply, Submodule.coe_smul]
    show fderiv ℝ (c • f.val) x w = c * _
    have hf : ContDiff ℝ ∞ f.val := f.2
    rw [fderiv_const_smul (hf.differentiable (by simp) x)]
    rfl

lemma son44_dv_apply (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E)
    (f : smoothFunctions E) (x : E) : ((son44_dv E w) f).val x = fderiv ℝ f.val x w := rfl

lemma son44_dv_dv (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (w w' : E)
    (f : smoothFunctions E) (x : E) :
    ((son44_dv E w) ((son44_dv E w') f)).val x = fderiv ℝ (fderiv ℝ f.val) x w w' := by
  have hf : ContDiff ℝ ∞ f.val := f.2
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f.val) := hf.fderiv_right (by simp)
  have hd : HasFDerivAt (fderiv ℝ f.val) (fderiv ℝ (fderiv ℝ f.val) x) x :=
    (h1.differentiable (by simp) x).hasFDerivAt
  have h2 := (ContinuousLinearMap.apply ℝ ℝ w').hasFDerivAt.comp x hd
  rw [son44_dv_apply]
  have : (((son44_dv E w') f).val : E → ℝ) = (ContinuousLinearMap.apply ℝ ℝ w') ∘ fderiv ℝ f.val := rfl
  rw [this, h2.fderiv]
  rfl

lemma son44_comm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (w w' : E) :
    son44_dv E w * son44_dv E w' = son44_dv E w' * son44_dv E w := by
  ext f x
  show ((son44_dv E w) ((son44_dv E w') f)).val x = ((son44_dv E w') ((son44_dv E w) f)).val x
  rw [son44_dv_dv, son44_dv_dv]
  have hf : ContDiff ℝ ∞ f.val := f.2
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness]; norm_cast)) w w'

noncomputable def son44_phi (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Submodule ℝ E) (sectionMap : (E ⧸ F) →ₗ[ℝ] E) :
    (E ⧸ F) →ₗ[ℝ] Module.End ℝ (smoothFunctions E) :=
  { toFun := fun v => son44_dv E (sectionMap v)
    map_add' := fun v w => by
      ext f x
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply]
      show fderiv ℝ f.val x (sectionMap v + sectionMap w) = _
      simp [son44_dv_apply]
    map_smul' := fun c v => by
      ext f x
      simp only [map_smul, RingHom.id_apply, LinearMap.smul_apply, Submodule.coe_smul,
        Pi.smul_apply]
      show fderiv ℝ f.val x (c • sectionMap v) = _
      simp [son44_dv_apply] }

open scoped IsMulCommutative in
theorem OMA.solution : type_of% @OMA.S_mo_378386.main := by
  intro E _ _ F sectionMap _
  obtain ⟨φ, hφ⟩ : ∃ φ : (E ⧸ F) →ₗ[ℝ] Module.End ℝ (smoothFunctions E),
      ∀ v, φ v = son44_dv E (sectionMap v) := ⟨son44_phi E F sectionMap, fun v => rfl⟩
  have hcomm : ∀ a ∈ Set.range φ, ∀ b ∈ Set.range φ, a * b = b * a := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [hφ, hφ]
    exact son44_comm E _ _
  have hC := Algebra.isMulCommutative_adjoin ℝ hcomm
  let ψ : (E ⧸ F) →ₗ[ℝ] Algebra.adjoin ℝ (Set.range φ) :=
    { toFun := fun v => ⟨φ v, Algebra.subset_adjoin ⟨v, rfl⟩⟩
      map_add' := fun v w => by apply Subtype.ext; simp
      map_smul' := fun c v => by apply Subtype.ext; simp }
  obtain ⟨D, hD⟩ : ∃ D : SymmetricAlgebra ℝ (E ⧸ F) →ₐ[ℝ] Module.End ℝ (smoothFunctions E),
      ∀ v f x, ((D (SymmetricAlgebra.ι ℝ (E ⧸ F) v)) f).val x =
        fderiv ℝ f.val x (sectionMap v) := by
    refine ⟨(Algebra.adjoin ℝ (Set.range φ)).val.comp (SymmetricAlgebra.lift ψ), ?_⟩
    intro v f x
    simp [ψ, hφ, son44_dv_apply]
  refine ⟨D, hD, fun D' hD' => ?_⟩
  apply AlgHom.ext
  intro a
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => simp [AlgHom.commutes]
  | ι v =>
    ext f x
    rw [hD', hD]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
