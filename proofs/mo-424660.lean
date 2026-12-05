import OMAStatements.S_mo_424660

open BoundedContinuousFunction OMA.S_mo_424660

lemma son52_ext {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (hnorm : ∀ f, ‖T f‖ = ‖f‖)
    (l : StrongDual ℝ E) :
    ∃ L : StrongDual ℝ F, (∀ f : E, L (T f) = l f) ∧ ‖L‖ = ‖l‖ := by
  have hinj : Function.Injective (T : E →ₗ[ℝ] F) := by
    intro f g h
    have : ‖f - g‖ = 0 := by
      rw [← hnorm, map_sub]
      have : T f = T g := h
      rw [this, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  let p : Submodule ℝ F := LinearMap.range (T : E →ₗ[ℝ] F)
  let eqv := LinearEquiv.ofInjective (T : E →ₗ[ℝ] F) hinj
  let l₀ : p →ₗ[ℝ] ℝ := (l : E →ₗ[ℝ] ℝ) ∘ₗ eqv.symm.toLinearMap
  have hl₀ : ∀ f : E, l₀ ⟨T f, ⟨f, rfl⟩⟩ = l f := by
    intro f
    have : eqv.symm ⟨T f, ⟨f, rfl⟩⟩ = f := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp [l₀, this]
  have hbd : ∀ x, ‖l₀ x‖ ≤ ‖l‖ * ‖x‖ := by
    intro x
    obtain ⟨f, hf⟩ := x.2
    have hx : x = ⟨T f, ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
    rw [hx, hl₀]
    calc ‖l f‖ ≤ ‖l‖ * ‖f‖ := l.le_opNorm f
      _ = ‖l‖ * ‖(⟨T f, ⟨f, rfl⟩⟩ : p)‖ := by
        congr 1; exact (hnorm f).symm
  let l₁ : StrongDual ℝ p := LinearMap.mkContinuous l₀ ‖l‖ (fun x => hbd x)
  have hn : ‖l₁‖ = ‖l‖ := by
    apply le_antisymm
    · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
    · refine l.opNorm_le_bound (ContinuousLinearMap.opNorm_nonneg l₁) (fun f => ?_)
      have h1 : l f = l₁ ⟨T f, ⟨f, rfl⟩⟩ := (hl₀ f).symm
      rw [h1]
      calc ‖l₁ ⟨T f, ⟨f, rfl⟩⟩‖ ≤ ‖l₁‖ * ‖(⟨T f, ⟨f, rfl⟩⟩ : p)‖ :=
            l₁.le_opNorm _
        _ = ‖l₁‖ * ‖f‖ := by
          congr 1; exact hnorm f
  obtain ⟨g, hg1, hg2⟩ := exists_extension_norm_eq p l₁
  refine ⟨g, fun f => ?_, hg2.trans hn⟩
  have := hg1 ⟨T f, ⟨f, rfl⟩⟩
  rw [this]
  exact hl₀ f

lemma son52_part1 (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (e : C(Y, X))
    (he : Function.Bijective e) (l : StrongDual ℝ (X →ᵇ ℝ)) :
    ∃ L : StrongDual ℝ (Y →ᵇ ℝ),
        (∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f) ∧ ‖L‖ = ‖l‖ := by
  let T : (X →ᵇ ℝ) →L[ℝ] (Y →ᵇ ℝ) := compContinuousCLM ℝ ℝ e
  have hT : ∀ f, T f = f.compContinuous e := fun f => rfl
  have hnorm : ∀ f, ‖T f‖ = ‖f‖ := by
    intro f
    apply le_antisymm
    · rw [hT]; exact norm_compContinuous_le f e
    · rw [norm_le (norm_nonneg _)]
      intro x
      obtain ⟨y, rfl⟩ := he.2 x
      have := norm_coe_le_norm (T f) y
      simpa [hT] using this
  exact son52_ext T hnorm l

noncomputable def son52_ev (Z : Type) [TopologicalSpace Z] (z : Z) : StrongDual ℝ (Z →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 (fun f => by simpa using norm_coe_le_norm f z)

lemma son52_ev_apply (Z : Type) [TopologicalSpace Z] (z : Z) (f : Z →ᵇ ℝ) :
    son52_ev Z z f = f z := rfl

lemma son52_ev_norm (Z : Type) [TopologicalSpace Z] (z : Z) : ‖son52_ev Z z‖ = 1 := by
  have : Nonempty Z := ⟨z⟩
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · have h := (son52_ev Z z).le_opNorm (const Z (1 : ℝ))
    rw [son52_ev_apply, norm_const_eq] at h
    simpa using h

lemma son52_const (f : CoarseReal →ᵇ ℝ) (x y : CoarseReal) : f x = f y := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  have hop : ∀ W : Set ℝ, IsOpen W → (f ⁻¹' W).Nonempty → f ⁻¹' W = Set.univ := by
    intro W hW hne'
    have h1 : IsOpen (f ⁻¹' W) := hW.preimage f.continuous
    rcases (IndiscreteTopology.isOpen_iff (α := CoarseReal) _).mp h1 with h | h
    · exact absurd hne' (by rw [h]; simp)
    · exact h
  have hxm : f ⁻¹' U = Set.univ := hop U hU ⟨x, hxU⟩
  have hym : f y ∈ U := by
    have : y ∈ f ⁻¹' U := by rw [hxm]; trivial
    exact this
  exact Set.disjoint_left.mp hUV hym hyV

theorem OMA.solution : type_of% @OMA.S_mo_424660.main := by
  refine ⟨fun X Y _ _ e he l => son52_part1 X Y e he l, ?_⟩
  let z0 : CoarseReal := forgetTopology 0
  let z1 : CoarseReal := forgetTopology 1
  refine ⟨son52_ev CoarseReal z0, son52_ev ℝ 0, son52_ev ℝ 1, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun L => L (ofNormedAddCommGroup Real.sin Real.continuous_sin 1 Real.abs_sin_le_one)) h
    simp only [son52_ev_apply] at this
    change Real.sin 0 = Real.sin 1 at this
    rw [Real.sin_zero] at this
    have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    linarith
  · intro f
    refine ⟨rfl, ?_⟩
    show f z1 = f z0
    exact son52_const f _ _
  · rw [son52_ev_norm, son52_ev_norm]
  · rw [son52_ev_norm, son52_ev_norm]
