import OMAStatements.S_mo_472677

open CategoryTheory Limits OMA.S_mo_472677

abbrev D := (PUnit.{1} ⥤ FGModuleCat.{0} ℚ)

lemma fg_inj_obj (X : FGModuleCat.{0} ℚ) : Injective X := by
  refine ⟨fun {A B} g f hf => ?_⟩
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  have hm : Mono (F.map f) := inferInstance
  have hi := (ModuleCat.mono_iff_injective _).1 hm
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (ModuleCat.Hom.hom (F.map f)) (by
    rw [LinearMap.ker_eq_bot]; exact hi)
  refine ⟨F.preimage (ModuleCat.ofHom l ≫ F.map g), ?_⟩
  apply F.map_injective
  rw [F.map_comp, F.map_preimage, ← Category.assoc]
  have : F.map f ≫ ModuleCat.ofHom l = 𝟙 _ := by
    ext x
    exact congrArg (fun φ => φ x) hl
  rw [this, Category.id_comp]

lemma D_inj (X : D) : Injective X := by
  refine ⟨fun {A B} g f hf => ?_⟩
  have hm : ∀ k, Mono (f.app k) := (NatTrans.mono_iff_mono_app f).1 hf
  obtain ⟨h, hh⟩ := (fg_inj_obj (X.obj PUnit.unit)).factors (g.app PUnit.unit) (f.app PUnit.unit)
  refine ⟨⟨fun k => h, ?_⟩, ?_⟩
  · intro a b u
    cases a; cases b
    have : u = 𝟙 _ := Subsingleton.elim _ _
    subst this
    simp
  · apply NatTrans.ext; funext k; cases k; exact hh

open HomologicalComplex ZeroObject

noncomputable abbrev V : D := (Functor.const (PUnit.{1})).obj (FGModuleCat.of ℚ ℚ)

abbrev c1 := ComplexShape.up ℤ

lemma rel : c1.Rel (-1) 0 := by simp [c1]

lemma V_not_zero : ¬ IsZero V := by
  intro h
  have h1 : IsZero (V.obj PUnit.unit) := Functor.map_isZero ((evaluation _ _).obj PUnit.unit) h
  have h2 : (𝟙 (V.obj PUnit.unit)) = 0 := h1.eq_of_src _ _
  have h3 := congrArg (fun φ => (ModuleCat.Hom.hom φ.hom) (1:ℚ)) h2
  simp at h3

noncomputable abbrev Ic : CochainComplex D ℤ := (single D c1 0).obj V
noncomputable abbrev Kc : CochainComplex D ℤ := (single D c1 (-1)).obj V
noncomputable abbrev Jc : CochainComplex D ℤ := double (𝟙 V) rel

noncomputable def fI : Ic ⟶ Jc :=
  mkHomFromSingle (j := 0) (A := V) (doubleXIso₁ (𝟙 V) rel (by norm_num)).inv
    (fun k _ => by
      have : Jc.d 0 k = 0 := double_d_eq_zero₀ _ _ _ _ (by norm_num)
      rw [this, comp_zero])

noncomputable def gK : Jc ⟶ Kc :=
  mkHomFromDouble rel (by norm_num) (singleObjXSelf c1 (-1) V).inv 0
    (by rw [comp_zero]; simp [Kc, single_obj_d]) (fun k _ => by simp)

lemma fg : fI ≫ gK = 0 := by
  apply from_single_hom_ext
  simp [fI, gK]

noncomputable abbrev Sc : ShortComplex (CochainComplex D ℤ) := ShortComplex.mk fI gK fg

lemma Sc_exact : Sc.ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  by_cases h0 : n = 0
  · subst h0
    have hz0 : IsZero (Kc.X 0) := isZero_single_obj_X c1 (-1) V 0 (by norm_num)
    have hz : IsZero ((Sc.map (eval D c1 0)).X₃) := hz0
    have hg : (Sc.map (eval D c1 0)).g = 0 := hz.eq_of_tgt _ _
    have hiso : IsIso (fI.f 0) := by
      have : fI.f 0 = (singleObjXSelf c1 0 V).hom ≫ (doubleXIso₁ (𝟙 V) rel (by norm_num)).inv := by
        simp [fI]
      rw [this]
      infer_instance
    have hmono : Mono (Sc.map (eval D c1 0)).f := (inferInstance : Mono (fI.f 0))
    have hepi : Epi (Sc.map (eval D c1 0)).f := (inferInstance : Epi (fI.f 0))
    exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_epi _ hg).2 hepi) hmono (hz.epi _)
  by_cases h1 : n = -1
  · subst h1
    have hz0 : IsZero (Ic.X (-1)) := isZero_single_obj_X c1 0 V (-1) (by norm_num)
    have hz : IsZero ((Sc.map (eval D c1 (-1))).X₁) := hz0
    have hf : (Sc.map (eval D c1 (-1))).f = 0 := hz.eq_of_src _ _
    have hiso : IsIso (gK.f (-1)) := by
      have : gK.f (-1) = (doubleXIso₀ (𝟙 V) rel).hom ≫ (singleObjXSelf c1 (-1) V).inv := by
        simp [gK]
      rw [this]
      infer_instance
    have hmono : Mono (Sc.map (eval D c1 (-1))).g := (inferInstance : Mono (gK.f (-1)))
    have hepi : Epi (Sc.map (eval D c1 (-1))).g := (inferInstance : Epi (gK.f (-1)))
    exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_mono _ hf).2 hmono) (hz.mono _) hepi
  · have hz : IsZero ((Sc.map (eval D c1 n)).X₂) := isZero_double_X (𝟙 V) rel n h1 h0
    have ha : IsZero ((Sc.map (eval D c1 n)).X₁) := (isZero_single_obj_X c1 0 V n h0 : IsZero (Ic.X n))
    have hb : IsZero ((Sc.map (eval D c1 n)).X₃) := (isZero_single_obj_X c1 (-1) V n h1 : IsZero (Kc.X n))
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ hz) (ha.mono _) (hb.epi _)

lemma no_split : ¬ Nonempty Sc.Splitting := by
  rintro ⟨sp⟩
  have hdm : Mono (Jc.d (-1) 0) := by
    rw [double_d (𝟙 V) rel (by norm_num)]
    infer_instance
  have h1 : sp.s.f (-1) ≫ Jc.d (-1) 0 = 0 := by
    rw [sp.s.comm (-1) 0]
    have : Kc.d (-1) 0 = 0 := by simp [Kc, single_obj_d]
    rw [this, zero_comp]
  have h2 : sp.s.f (-1) = 0 := by
    have : sp.s.f (-1) ≫ Jc.d (-1) 0 = 0 ≫ Jc.d (-1) 0 := by rw [h1, zero_comp]
    exact (cancel_mono _).1 this
  have h3 : sp.s.f (-1) ≫ gK.f (-1) = 𝟙 _ := by
    have := congrArg (fun φ => φ.f (-1)) sp.s_g
    simpa using this
  rw [h2, zero_comp] at h3
  have hz : IsZero (Kc.X (-1)) := by
    rw [IsZero.iff_id_eq_zero]; exact h3.symm
  exact V_not_zero (IsZero.of_iso hz (singleObjXSelf c1 (-1) V).symm)

lemma bd_single (j : ℤ) : OMA.S_mo_472677.IsBounded ((single D c1 j).obj V) :=
  ⟨j, j, fun n hn => isZero_single_obj_X c1 j V n (by omega)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472677.main) := by
  intro h
  refine no_split (h PUnit.{1} ℚ Sc Sc_exact (bd_single 0) ?_ (bd_single (-1)) (fun n => D_inj _)
    (fun n => D_inj _) (fun n => D_inj _))
  exact ⟨-1, 0, fun n hn => isZero_double_X (𝟙 V) rel n (by omega) (by omega)⟩
