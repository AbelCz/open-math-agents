import OMAStatements.S_mo_479885

open OMA.S_mo_479885

lemma lift_inl {X : Type*} {H : Type*} [Group H] (f : X ⊕ Unit → H) (w : FreeGroup X) :
    FreeGroup.lift f (FreeGroup.map Sum.inl w) = FreeGroup.lift (f ∘ Sum.inl) w := by
  have : (FreeGroup.lift f).comp (FreeGroup.map Sum.inl) = FreeGroup.lift (f ∘ Sum.inl) := by
    ext x; simp
  exact congrArg (fun φ => φ w) this

lemma ext_rel {X : Type*} (R : Finset (FreeGroup X)) :
    ∀ r ∈ extendedRelators R, ∃ r' ∈ (R : Set (FreeGroup X)), r = FreeGroup.map Sum.inl r' := by
  intro r hr
  rcases hr with ⟨r', hr', rfl⟩ | ⟨r', hr', _⟩
  · exact ⟨r', hr', rfl⟩
  · exact absurd hr' (by simp)

noncomputable def rho (G : Type*) [Group G] : G →* Equiv.Perm (G × Bool) where
  toFun g := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl Bool)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_479885.main := by
  classical
  intro X _ R
  constructor
  · intro hab
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    obtain ⟨g, hg⟩ := exists_ne (1 : PresentedGroup (R : Set (FreeGroup X)))
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ g
    set G := PresentedGroup (R : Set (FreeGroup X))
    let σ : Equiv.Perm (G × Bool) := Equiv.swap (1, false) (1, true)
    let f : X ⊕ Unit → Equiv.Perm (G × Bool) :=
      Sum.elim (fun x => rho G (PresentedGroup.of x)) (fun _ => σ)
    have hlift : ∀ w' : FreeGroup X, FreeGroup.lift f (FreeGroup.map Sum.inl w')
        = rho G (PresentedGroup.mk _ w') := by
      intro w'
      rw [lift_inl]
      have : (FreeGroup.lift (f ∘ Sum.inl)) = (rho G).comp (PresentedGroup.mk _) := by
        apply FreeGroup.ext_hom
        intro x
        simp [f, PresentedGroup.of]
      exact congrArg (fun φ => φ w') this
    have hr : ∀ r ∈ extendedRelators R, FreeGroup.lift f r = 1 := by
      intro r hr
      obtain ⟨r', hr', rfl⟩ := ext_rel R r hr
      rw [hlift, PresentedGroup.one_of_mem hr', map_one]
    let φ := PresentedGroup.toGroup hr
    have ha := hab (PresentedGroup.mk _ (FreeGroup.map Sum.inl w)) (PresentedGroup.of (Sum.inr ()))
    have h1 : φ (PresentedGroup.mk _ (FreeGroup.map Sum.inl w)) = rho G (PresentedGroup.mk _ w) := by
      have : φ.comp (PresentedGroup.mk _) = FreeGroup.lift f := by
        apply FreeGroup.ext_hom
        intro x
        exact PresentedGroup.toGroup.of hr
      have h2 := congrArg (fun ψ => ψ (FreeGroup.map Sum.inl w)) this
      simp only [MonoidHom.comp_apply] at h2
      rw [h2, hlift]
    have h3 : φ (PresentedGroup.of (Sum.inr ())) = σ := by
      simp [φ, f]
    have hc := congrArg φ ha
    rw [map_mul, map_mul, h1, h3] at hc
    have := congrArg (fun p => p (1, false)) hc
    simp only [Equiv.Perm.mul_apply] at this
    have e1 : σ (1, false) = (1, true) := by simp [σ]
    have hne : (PresentedGroup.mk _ w) ≠ 1 := hg
    have e2 : (rho G (PresentedGroup.mk _ w)) (1, false) = (PresentedGroup.mk _ w, false) := by
      simp [rho]
    have e3 : (rho G (PresentedGroup.mk _ w)) (1, true) = (PresentedGroup.mk _ w, true) := by
      simp [rho]
    rw [e1, e3, e2] at this
    have e4 : σ ((PresentedGroup.mk _ w : G), false) = (PresentedGroup.mk _ w, false) := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; exact hne (by simpa using congrArg Prod.fst h)
      · intro h; simp at h
    rw [e4] at this
    simp at this
  · intro hs a b
    have hrel : ∀ r ∈ (R : Set (FreeGroup X)),
        FreeGroup.lift (fun x : X => (PresentedGroup.of (Sum.inl x) : PresentedGroup (extendedRelators R))) r = 1 := by
      intro r hr
      have : FreeGroup.lift (fun x : X => (PresentedGroup.of (Sum.inl x) : PresentedGroup (extendedRelators R)))
          = (PresentedGroup.mk (extendedRelators R)).comp (FreeGroup.map Sum.inl) := by
        apply FreeGroup.ext_hom
        intro x
        simp [PresentedGroup.of]
      rw [this]
      exact PresentedGroup.one_of_mem (Or.inl ⟨r, hr, rfl⟩)
    let ψ := PresentedGroup.toGroup hrel
    have hgen : ∀ x : X, (PresentedGroup.of (Sum.inl x) : PresentedGroup (extendedRelators R)) = 1 := by
      intro x
      have h1 : ψ (PresentedGroup.of x) = PresentedGroup.of (Sum.inl x) := PresentedGroup.toGroup.of hrel
      have h2 : (PresentedGroup.of x : PresentedGroup (R : Set (FreeGroup X))) = 1 := Subsingleton.elim _ _
      rw [← h1, h2, map_one]
    set t : PresentedGroup (extendedRelators R) := PresentedGroup.of (Sum.inr ()) with ht
    have hmem : ∀ c : PresentedGroup (extendedRelators R), c ∈ Subgroup.zpowers t := by
      intro c
      have hle : Subgroup.closure (Set.range (PresentedGroup.of : X ⊕ Unit → PresentedGroup (extendedRelators R)))
          ≤ Subgroup.zpowers t := by
        rw [Subgroup.closure_le]
        rintro _ ⟨z, rfl⟩
        rcases z with x | u
        · rw [hgen x]; exact one_mem _
        · cases u; exact Subgroup.mem_zpowers t
      have := hle (by rw [PresentedGroup.closure_range_of]; trivial : c ∈ Subgroup.closure (Set.range (PresentedGroup.of : X ⊕ Unit → PresentedGroup (extendedRelators R))))
      exact this
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hmem a)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hmem b)
    exact (Commute.zpow_zpow_self t m n).eq
