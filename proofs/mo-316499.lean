import OMAStatements.S_mo_316499

open CategoryTheory ShortComplex

namespace OMA.S_mo_316499

noncomputable def son56_f {G : Type} [Group G] (χ : G →* ℤˣ) : signRep χ ⟶ signRep χ :=
  Rep.ofHom { toFun := fun x => x + x
              map_add' := by intro a b; show (a+b)+(a+b) = (a+a)+(b+b); ring
              map_smul' := by intro c x; simp; ring
              isIntertwining' := by
                intro g; apply LinearMap.ext; intro x; simp only [LinearMap.coe_comp, Function.comp_apply]
                change ((χ g : ℤ) * x) + ((χ g : ℤ) * x) = (χ g : ℤ) * (x + x)
                ring }

noncomputable def son56_g {G : Type} [Group G] (χ : G →* ℤˣ) : signRep χ ⟶ Rep.trivial ℤ G (ZMod 2) :=
  Rep.ofHom { toFun := fun x => (x : ZMod 2)
              map_add' := by intros; simp
              map_smul' := by intros; simp
              isIntertwining' := by
                intro g; apply LinearMap.ext; intro x; simp only [LinearMap.coe_comp, Function.comp_apply]
                change (((χ g : ℤ) * x : ℤ) : ZMod 2) = (x : ZMod 2)
                rcases Int.units_eq_one_or (χ g) with h | h <;> rw [h]
                · simp
                · have : (-1 : ZMod 2) = 1 := by decide
                  simp [this] }


lemma son56_zero {G : Type} [Group G] (χ : G →* ℤˣ) : son56_f χ ≫ son56_g χ = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext; intro x
  change (((x + x : ℤ)) : ZMod 2) = 0
  push_cast
  have : ∀ y : ZMod 2, y + y = 0 := by decide
  exact this _

noncomputable def son56_X {G : Type} [Group G] (χ : G →* ℤˣ) : ShortComplex.{0} (Rep ℤ G) :=
  ShortComplex.mk (son56_f χ) (son56_g χ) (son56_zero χ)

lemma son56_ses_gen {k G : Type} [CommRing k] [Group G] (S : ShortComplex (Rep k G))
    (hf : Function.Injective S.f.hom)
    (hex : ∀ x : S.X₂, S.g.hom x = 0 → ∃ y, S.f.hom y = x)
    (hg : Function.Surjective S.g.hom) : S.ShortExact where
  exact := (forget₂ (Rep k G) (ModuleCat k)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 hex
  mono_f := (Rep.mono_iff_injective _).2 hf
  epi_g := (Rep.epi_iff_surjective _).2 hg

lemma son56_ses {G : Type} [Group G] (χ : G →* ℤˣ) : (son56_X χ).ShortExact := by
  refine son56_ses_gen _ ?_ ?_ ?_
  · intro (a : ℤ) (b : ℤ) h
    have h' : a + a = b + b := h
    show a = b
    omega
  · intro (x : ℤ) hx
    change ((x : ℤ) : ZMod 2) = 0 at hx
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
    exact ⟨y, by change y + y = x; omega⟩
  · intro (z : ZMod 2)
    refine ⟨((z.val : ℕ) : ℤ), ?_⟩
    change (((z.val : ℕ) : ℤ) : ZMod 2) = z
    simp

lemma son56_fadd {G : Type} [Group G] (n : ℕ) (A B : Rep ℤ G) (f g : A ⟶ B) : (groupCohomology.functor ℤ G n).map (f + g) = (groupCohomology.functor ℤ G n).map f + (groupCohomology.functor ℤ G n).map g := by
  simp only [groupCohomology.functor_map, groupCohomology.map]
  change HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℤ G).map (f+g)) n = HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℤ G).map f) n + HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℤ G).map g) n
  rw [Functor.map_add, HomologicalComplex.homologyMap_add]

lemma son56_split {V U W : Type} [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]
    (g : V →+ U) (d : U →+ W) (hU : ∀ u : U, u + u = 0)
    (h1 : ∀ v, g v = 0 ↔ ∃ w, v = w + w)
    (h2 : ∀ u, d u = 0 ↔ ∃ v, g v = u)
    (h3 : ∀ w : W, w + w = 0 → ∃ u, d u = w) (h4 : ∀ u, d u + d u = 0) :
    Nonempty (U ≃+ (V ⧸ LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V))) ×
      LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W))) := by
  classical
  let P := LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V))
  let K := LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W))
  have hK : ∀ k : K, k + k = 0 := by
    intro k
    have := LinearMap.mem_ker.mp k.2
    exact Subtype.ext this
  have hmem : ∀ u, d u ∈ K := fun u => LinearMap.mem_ker.mpr (h4 u)
  letI : Module (ZMod 2) U := AddCommGroup.zmodModule (by intro u; simpa [two_nsmul] using hU u)
  letI : Module (ZMod 2) K := AddCommGroup.zmodModule (by intro u; simpa [two_nsmul] using hK u)
  let d' : U →+ K := AddMonoidHom.codRestrict d K.toAddSubgroup hmem
  let dl : U →ₗ[ZMod 2] K := AddMonoidHom.toZModLinearMap 2 d'
  have hs : LinearMap.range dl = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro k
    obtain ⟨u, hu⟩ := h3 k.1 (by simpa using hK k |> congrArg Subtype.val)
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨s, hsec⟩ := LinearMap.exists_rightInverse_of_surjective dl hs
  have hds : ∀ k : K, d (s k) = k := by
    intro k
    have := congrArg (fun f => f k) hsec
    simpa [dl, d'] using congrArg Subtype.val this
  let gl : V →ₗ[ℤ] U := g.toIntLinearMap
  let g' : (V ⧸ P) →ₗ[ℤ] U := P.liftQ gl (by
      rintro v ⟨w, rfl⟩
      exact (h1 _).2 ⟨w, by simp⟩)
  have hg' : ∀ v : V, g' (P.mkQ v) = g v := fun v => rfl
  let ψ : (V ⧸ P) × K →+ U :=
    g'.toAddMonoidHom.coprod (s.toAddMonoidHom)
  have hψ : Function.Bijective ψ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, k⟩ hx
      have hx' : g' x + s k = 0 := hx
      obtain ⟨v, rfl⟩ := P.mkQ_surjective x
      have e1 : d (g' (P.mkQ v)) = 0 := by
        rw [hg']; exact (h2 _).2 ⟨v, rfl⟩
      have : k = 0 := by
        have := congrArg d hx'
        rw [map_add, e1, zero_add, hds, map_zero] at this
        exact Subtype.ext this
      subst this
      simp only [map_zero, add_zero] at hx'
      rw [hg'] at hx'
      obtain ⟨w, hw⟩ := (h1 v).1 hx'
      have : P.mkQ v = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨w, by simp [hw]⟩
      simp [this]
    · intro u
      have : d (u - s ⟨d u, hmem u⟩) = 0 := by
        rw [map_sub, hds]; simp
      obtain ⟨v, hv⟩ := (h2 _).1 this
      refine ⟨(P.mkQ v, ⟨d u, hmem u⟩), ?_⟩
      show g v + s _ = u
      rw [hv]; simp
  exact ⟨(AddEquiv.ofBijective ψ hψ).symm⟩

lemma son56_f_eq {G : Type} [Group G] (χ : G →* ℤˣ) : son56_f χ = 𝟙 _ + 𝟙 _ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext; intro x
  rfl

lemma son56_T_eq {G : Type} [Group G] : (𝟙 (Rep.trivial ℤ G (ZMod 2))) + 𝟙 _ = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext; intro x
  change x + x = 0
  have : ∀ y : ZMod 2, y + y = 0 := by decide
  exact this _

theorem son56_main : ∀ (G : Type) [Group G] (χ : G →* ℤˣ) (n : ℕ),
    let V := groupCohomology (signRep χ) n
    let W := groupCohomology (signRep χ) (n + 1)
    let U := groupCohomology (Rep.trivial ℤ G (ZMod 2)) n
    Nonempty (U ≃+ (V ⧸ LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V))) ×
      LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W))) := by
  intro G _ χ n V W U
  have hX := son56_ses χ
  have hf : ∀ m (w : groupCohomology (signRep χ) m),
      ((groupCohomology.functor ℤ G m).map (son56_f χ)).hom w = w + w := by
    intro m w
    rw [son56_f_eq, son56_fadd, CategoryTheory.Functor.map_id, ModuleCat.hom_add]
    rfl
  have hT : ∀ (u : U), u + u = 0 := by
    intro u
    have := congrArg (fun φ => ((groupCohomology.functor ℤ G n).map φ).hom u)
      (son56_T_eq (G := G))
    rw [son56_fadd, CategoryTheory.Functor.map_id, ModuleCat.hom_add, CategoryTheory.Functor.map_zero] at this
    exact this
  have e2 := groupCohomology.mapShortComplex₂_exact hX n
  have e3 := groupCohomology.mapShortComplex₃_exact hX (i := n) (j := n + 1) rfl
  have e1 := groupCohomology.mapShortComplex₁_exact hX (i := n) (j := n + 1) rfl
  have z1 := ShortComplex.moduleCat_zero_apply (groupCohomology.mapShortComplex₁ hX (i := n) (j := n + 1) rfl)
  have z2 := ShortComplex.moduleCat_zero_apply (groupCohomology.mapShortComplex₂ (son56_X χ) n)
  have z3 := ShortComplex.moduleCat_zero_apply (groupCohomology.mapShortComplex₃ hX (i := n) (j := n + 1) rfl)
  rw [ShortComplex.moduleCat_exact_iff] at e1 e2 e3
  refine son56_split
    ((groupCohomology.functor ℤ G n).map (son56_X χ).g).hom.toAddMonoidHom
    (groupCohomology.δ hX n (n + 1) rfl).hom.toAddMonoidHom hT ?_ ?_ ?_ ?_
  · intro v
    constructor
    · intro h
      obtain ⟨w, hw⟩ := e2 v h
      exact ⟨w, by rw [← hw]; exact hf n w⟩
    · rintro ⟨w, rfl⟩
      have := z2 w
      rw [show (groupCohomology.mapShortComplex₂ (son56_X χ) n).f w = w + w from hf n w] at this
      exact this
  · intro u
    constructor
    · intro h
      exact e3 u h
    · rintro ⟨v, rfl⟩
      exact z3 v
  · intro w hw
    refine e1 w ?_
    show ((groupCohomology.functor ℤ G (n+1)).map (son56_f χ)).hom w = 0
    rw [hf]; exact hw
  · intro u
    have := z1 u
    have h2 : ((groupCohomology.functor ℤ G (n+1)).map (son56_f χ)).hom (groupCohomology.δ hX n (n + 1) rfl u) = _ + _ := hf (n+1) _
    exact h2.symm.trans this


end OMA.S_mo_316499

theorem OMA.solution : type_of% @OMA.S_mo_316499.main := by
  exact OMA.S_mo_316499.son56_main
