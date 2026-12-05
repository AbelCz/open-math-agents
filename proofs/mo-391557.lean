import OMAStatements.S_mo_391557

open CategoryTheory CategoryTheory.Limits

namespace SON50

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- (x,z) ↦ (x + g z, z) -/
lemma elemL {A B : C} (g : B ⟶ A) : ∃ θ : A ⊞ B ≅ A ⊞ B,
    θ.hom = biprod.desc biprod.inl (g ≫ biprod.inl + biprod.inr) :=
  ⟨{ hom := biprod.desc biprod.inl (g ≫ biprod.inl + biprod.inr)
     inv := biprod.desc biprod.inl ((-g) ≫ biprod.inl + biprod.inr)
     hom_inv_id := by ext <;> simp
     inv_hom_id := by ext <;> simp }, rfl⟩

/-- (x,z) ↦ (x, z + k x) -/
lemma elemR {A B : C} (k : A ⟶ B) : ∃ θ : A ⊞ B ≅ A ⊞ B,
    θ.hom = biprod.desc (biprod.inl + k ≫ biprod.inr) biprod.inr :=
  ⟨{ hom := biprod.desc (biprod.inl + k ≫ biprod.inr) biprod.inr
     inv := biprod.desc (biprod.inl + (-k) ≫ biprod.inr) biprod.inr
     hom_inv_id := by ext <;> simp
     inv_hom_id := by ext <;> simp }, rfl⟩

lemma key {X Y Z : C} (f : X ⊞ Y ≅ X ⊞ Z) (hu : IsIso (biprod.inl ≫ f.hom ≫ biprod.fst)) :
    Nonempty (Y ≅ Z) := by
  set u : X ⟶ X := biprod.inl ≫ f.hom ≫ biprod.fst with hu_def
  set b : X ⟶ Z := biprod.inl ≫ f.hom ≫ biprod.snd
  set c : Y ⟶ X := biprod.inr ≫ f.hom ≫ biprod.fst
  obtain ⟨θ, hθ⟩ := elemL (A := X) (B := Y) (-(c ≫ inv u))
  obtain ⟨η, hη⟩ := elemR (A := X) (B := Z) (-(inv u ≫ b))
  let g : X ⊞ Y ≅ X ⊞ Z := θ ≪≫ f ≪≫ η
  have hf1 : biprod.inl ≫ f.hom = u ≫ biprod.inl + b ≫ biprod.inr := by
    ext <;> simp [u, b]
  have hη1 : biprod.inl ≫ η.hom = biprod.inl + (-(inv u ≫ b)) ≫ biprod.inr := by
    rw [hη]; simp
  have hη2 : biprod.inr ≫ η.hom = biprod.inr := by rw [hη]; simp
  have hηf : η.hom ≫ biprod.fst = biprod.fst := by rw [hη]; ext <;> simp
  have hθ1 : biprod.inl ≫ θ.hom = biprod.inl := by rw [hθ]; simp
  have hθ2 : biprod.inr ≫ θ.hom = (-(c ≫ inv u)) ≫ biprod.inl + biprod.inr := by
    rw [hθ]; simp
  have hg : g.hom = θ.hom ≫ f.hom ≫ η.hom := by simp [g]
  have h1 : biprod.inl ≫ g.hom = u ≫ biprod.inl := by
    rw [hg, ← Category.assoc, hθ1, ← Category.assoc, hf1]
    simp only [Preadditive.add_comp, Category.assoc, hη1, hη2, Preadditive.comp_add,
      Preadditive.comp_neg, Preadditive.neg_comp]
    simp
  have h2 : ∃ s : Y ⟶ Z, biprod.inr ≫ g.hom = s ≫ biprod.inr := by
    refine ⟨biprod.inr ≫ g.hom ≫ biprod.snd, ?_⟩
    ext
    · have : biprod.inr ≫ g.hom ≫ biprod.fst = 0 := by
        have e1 : biprod.inr ≫ g.hom ≫ biprod.fst = (biprod.inr ≫ θ.hom) ≫ f.hom ≫ biprod.fst := by
          rw [hg]; simp only [Category.assoc, hηf]
        rw [e1, hθ2]
        simp [u, c]
      simpa using this
    · simp
  obtain ⟨s, hs⟩ := h2
  refine ⟨⟨s, biprod.inr ≫ g.inv ≫ biprod.snd, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← Category.assoc, ← hs]
    simp
  · have e2 : biprod.inr ≫ g.inv = (biprod.inr ≫ g.inv ≫ biprod.fst) ≫ biprod.inl
        + (biprod.inr ≫ g.inv ≫ biprod.snd) ≫ biprod.inr := by
      ext <;> simp
    have e3 := congrArg (· ≫ g.hom ≫ biprod.snd) e2
    simp only [Category.assoc, Preadditive.add_comp] at e3
    have e4 : biprod.inl ≫ g.hom ≫ biprod.snd = 0 := by
      rw [← Category.assoc, h1]; simp
    rw [e4, ← Category.assoc biprod.inr g.hom, hs] at e3
    simpa using e3.symm

lemma main' : ∀ (C : Type*) [Category C] [Preadditive C] [HasBinaryBiproducts C] (X : C),
  (∀ (a p b : X ⟶ X), a ≫ p + b = 𝟙 X → ∃ q : X ⟶ X, IsIso (a + b ≫ q)) →
  ∀ (Y Z : C), Nonempty (X ⊞ Y ≅ X ⊞ Z) → Nonempty (Y ≅ Z) := by
  intro C _ _ _ X hyp Y Z ⟨e⟩
  have he1 : biprod.inl ≫ e.hom = (biprod.inl ≫ e.hom ≫ biprod.fst) ≫ biprod.inl
      + (biprod.inl ≫ e.hom ≫ biprod.snd) ≫ biprod.inr := by
    ext <;> simp
  have hrel : (biprod.inl ≫ e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv ≫ biprod.fst)
      + ((biprod.inl ≫ e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv ≫ biprod.fst)) = 𝟙 X := by
    have := congrArg (· ≫ e.inv ≫ biprod.fst) he1
    simp only [Category.assoc, Preadditive.add_comp, Iso.hom_inv_id_assoc] at this
    simpa using this.symm
  obtain ⟨q, hq⟩ := hyp _ _ _ hrel
  obtain ⟨η, hη⟩ := elemL (A := X) (B := Z) ((biprod.inr ≫ e.inv ≫ biprod.fst) ≫ q)
  apply key (e ≪≫ η)
  have : biprod.inl ≫ (e ≪≫ η).hom ≫ biprod.fst = (biprod.inl ≫ e.hom ≫ biprod.fst)
      + ((biprod.inl ≫ e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv ≫ biprod.fst)) ≫ q := by
    have e5 : (e ≪≫ η).hom = e.hom ≫ η.hom := rfl
    rw [e5, ← Category.assoc, ← Category.assoc, he1, hη]
    simp
  rw [this]
  exact hq

end SON50

theorem OMA.solution : type_of% @OMA.S_mo_391557.main := SON50.main'
