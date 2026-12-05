import OMAStatements.S_mo_498889

-- Problem: A general context for pasting lemmas (e.g. pullbacks, comma objects, etc.)
-- Upstream: formal-conjectures statements/mo-498889.lean:0 (declaration OMA.S_mo_498889.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_498889.main := by
  refine ⟨?_, ?_⟩
  · intro E B _ _ p a b c f g hg
    have : IsStronglyCartesian p (p.map g) g := hg
    constructor
    · intro hf
      have h1 : IsStronglyCartesian p (p.map f) f := hf
      have : IsStronglyCartesian p (p.map f ≫ p.map g) (f ≫ g) := inferInstance
      simpa using this
    · intro hfg
      have h2 : IsStronglyCartesian p (p.map f ≫ p.map g) (f ≫ g) := by simpa using hfg
      exact IsStronglyCartesian.of_comp p (f := p.map f) (g := p.map g) (φ := f) (ψ := g)
  · intro C _ a b f
    have key : ∀ {x y : Arrow C} (u : x ⟶ y) (r : x.right ⟶ y.right),
        Functor.IsHomLift (Arrow.rightFunc (C := C)) r u ↔ r = u.right := by
      intro x y u r
      constructor
      · intro h
        exact @IsHomLift.eq_of_isHomLift _ _ _ _ (Arrow.rightFunc (C := C)) x y r u h
      · rintro rfl
        exact Functor.IsHomLift.map (p := Arrow.rightFunc (C := C)) (φ := u)
    constructor
    · intro hSC
      refine IsPullback.mk' f.w ?_ ?_
      · intro T φ φ' h1 h2
        let a' : Arrow C := Arrow.mk (φ ≫ a.hom)
        let ψ : a' ⟶ a := Arrow.homMk φ (𝟙 _) (by simp [a'])
        let ψ' : a' ⟶ a := Arrow.homMk φ' (𝟙 _) (by simp [a', h2])
        have hψ : Functor.IsHomLift (Arrow.rightFunc (C := C)) (𝟙 a.right) ψ := (key ψ _).2 rfl
        have hψ' : Functor.IsHomLift (Arrow.rightFunc (C := C)) (𝟙 a.right) ψ' := (key ψ' _).2 rfl
        have := IsStronglyCartesian.ext Arrow.rightFunc f.right f (𝟙 a.right) (ψ := ψ) (ψ' := ψ')
          (Arrow.hom_ext _ _ (by simpa [ψ, ψ'] using h1) (by simp [ψ, ψ']))
        exact congrArg (fun u => u.left) this
      · intro T x y h
        let a' : Arrow C := Arrow.mk y
        let φ' : a' ⟶ b := Arrow.homMk x f.right h
        have hφ' : Functor.IsHomLift (Arrow.rightFunc (C := C)) (𝟙 a.right ≫ f.right) φ' :=
          (key φ' _).2 (by simp [φ'])
        have hl : Functor.IsHomLift (Arrow.rightFunc (C := C)) f.right φ' :=
          (key φ' _).2 (by simp [φ'])
        let χ := IsStronglyCartesian.map Arrow.rightFunc f.right f (g := 𝟙 a.right)
          (f' := f.right) (a' := a') (by simp) φ'
        have hfac : χ ≫ f = φ' := IsStronglyCartesian.fac Arrow.rightFunc f.right f (g := 𝟙 a.right)
          (f' := f.right) (a' := a') (by simp) φ'
        have hχ : Functor.IsHomLift (Arrow.rightFunc (C := C)) (𝟙 a.right) χ :=
          IsStronglyCartesian.map_isHomLift Arrow.rightFunc f.right f (g := 𝟙 a.right)
            (f' := f.right) (a' := a') (by simp) φ'
        have hr : 𝟙 a.right = χ.right :=
          @IsHomLift.eq_of_isHomLift _ _ _ _ (Arrow.rightFunc (C := C)) a' a (𝟙 a.right) χ hχ
        refine ⟨χ.left, ?_, ?_⟩
        · exact congrArg (fun u => u.left) hfac
        · have := χ.w
          simp only [a', Arrow.mk_hom] at this
          rw [this, ← hr]; simp
    · intro hP
      refine { toIsHomLift := Functor.IsHomLift.map (p := Arrow.rightFunc (C := C)) (φ := f)
               universal_property' := ?_ }
      intro a' g φ' hh
      change a'.right ⟶ a.right at g
      have hφ' : g ≫ f.right = φ'.right := (key φ' _).1 hh
      have hc : φ'.left ≫ b.hom = (a'.hom ≫ g) ≫ f.right := by
        rw [Category.assoc, hφ']; exact φ'.w
      let χ : a' ⟶ a := Arrow.homMk (hP.lift φ'.left (a'.hom ≫ g) hc) g (by simp)
      refine ⟨χ, ⟨(key χ g).2 rfl, ?_⟩, ?_⟩
      · exact Arrow.hom_ext _ _ (by simp [χ]) (by simpa [χ] using hφ')
      · rintro ψ ⟨hψ1, hψ2⟩
        have hψr : g = ψ.right :=
          @IsHomLift.eq_of_isHomLift _ _ _ _ (Arrow.rightFunc (C := C)) a' a g ψ hψ1
        have hl : ψ.left ≫ f.left = φ'.left := congrArg (fun u => u.left) hψ2
        refine Arrow.hom_ext _ _ ?_ hψr.symm
        apply hP.hom_ext
        · simpa [χ] using hl
        · have := ψ.w
          simp [χ, ← hψr] at this ⊢
