import OMAStatements.S_mo_312051
import Mathlib

open CategoryTheory

namespace Son18

/-- Large disjoint union of copies of the group Z/2. -/
def K := Type

instance : Category.{0} K where
  Hom A B := PLift (A = B) × Bool
  id A := (⟨rfl⟩, false)
  comp f g := (⟨f.1.down.trans g.1.down⟩, xor f.2 g.2)
  id_comp f := by
    obtain ⟨h, b⟩ := f
    simp
  comp_id f := by
    obtain ⟨h, b⟩ := f
    simp
  assoc f g h := by
    obtain ⟨a, b⟩ := f
    obtain ⟨c, d⟩ := g
    obtain ⟨e, f⟩ := h
    simp [Bool.xor_assoc]

lemma hom_ext {A B : K} (f g : A ⟶ B) (h : f.2 = g.2) : f = g := by
  obtain ⟨a, b⟩ := f
  obtain ⟨c, d⟩ := g
  simp only at h
  subst h
  have : a = c := Subsingleton.elim _ _
  subst this
  rfl

lemma comp_snd {A B C : K} (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).2 = xor f.2 g.2 := rfl

lemma id_snd (A : K) : (𝟙 A : A ⟶ A).2 = false := rfl

def U : K ⥤ Type where
  obj _ := Bool
  map f := TypeCat.ofHom (fun y => xor f.2 y)
  map_id A := by ext y; cases y <;> rfl
  map_comp f g := by
    ext y
    show xor (xor f.2 g.2) y = xor g.2 (xor f.2 y)
    cases f.2 <;> cases g.2 <;> cases y <;> rfl

lemma U_map_apply {A B : K} (f : A ⟶ B) (y : Bool) : (U.map f) y = xor f.2 y := rfl

end Son18

theorem OMA.solution : type_of% @OMA.S_mo_312051.main := by
  refine ⟨Son18.K, inferInstance, Son18.U, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun {A B} f g h => ?_⟩
    apply Son18.hom_ext
    have := ConcreteCategory.congr_hom h false
    have h3 : xor f.2 false = xor g.2 false := this
    simpa using h3
  · refine ⟨fun {A B} f _ => ?_⟩
    obtain ⟨⟨h⟩, b⟩ := f
    subst h
    refine ⟨⟨(⟨rfl⟩, b), ?_, ?_⟩⟩
    · apply Son18.hom_ext; simp [Son18.comp_snd, Son18.id_snd]
    · apply Son18.hom_ext; simp [Son18.comp_snd, Son18.id_snd]
  · intro J _ _
    refine ⟨fun {F} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
    have hxor : ∀ a b : Bool, xor a (xor a b) = b := by decide
    have hxor2 : ∀ a b : Bool, xor a b = false ↔ a = b := by decide
    let j0 : J := Classical.choice inferInstance
    let y : (s : Limits.Cone (F ⋙ Son18.U)) → s.pt → Bool :=
      fun s x => xor (c.π.app j0).2 ((s.π.app j0) x)
    have inv : ∀ (s : Limits.Cone (F ⋙ Son18.U)) (x : s.pt) (j : J),
        xor (c.π.app j).2 ((s.π.app j) x) = y s x := by
      intro s x j
      refine Nonempty.some <| isPreconnected_induction (fun j => xor (c.π.app j).2 ((s.π.app j) x) = y s x)
        ?_ ?_ (j₀ := j0) rfl j
      · intro j1 j2 f h
        have h1 := c.w f
        have h2 := ConcreteCategory.congr_hom (s.w f) x
        have h1' : (c.π.app j1 ≫ F.map f).2 = (c.π.app j2).2 := by rw [h1]
        rw [Son18.comp_snd] at h1'
        have h2' : xor (F.map f).2 ((s.π.app j1) x) = (s.π.app j2) x := h2
        rw [← h, ← h1', ← h2']
        revert h
        cases (c.π.app j1).2 <;> cases (F.map f).2 <;> cases (s.π.app j1) x <;> simp
      · intro j1 j2 f h
        have h1 := c.w f
        have h2 := ConcreteCategory.congr_hom (s.w f) x
        have h1' : (c.π.app j1 ≫ F.map f).2 = (c.π.app j2).2 := by rw [h1]
        rw [Son18.comp_snd] at h1'
        have h2' : xor (F.map f).2 ((s.π.app j1) x) = (s.π.app j2) x := h2
        rw [← h, ← h1', ← h2']
        revert h
        cases (c.π.app j1).2 <;> cases (F.map f).2 <;> cases (s.π.app j1) x <;> simp
    exact
    { lift := fun s => TypeCat.ofHom (fun x => y s x)
      fac := by
        intro s j
        ext x
        show xor (c.π.app j).2 (y s x) = (s.π.app j) x
        rw [← inv s x j]
        exact hxor _ _
      uniq := by
        intro s m hm
        ext x
        have := ConcreteCategory.congr_hom (hm j0) x
        have h3 : xor (c.π.app j0).2 (m x) = (s.π.app j0) x := this
        show m x = xor (c.π.app j0).2 ((s.π.app j0) x)
        rw [← h3]
        exact (hxor _ _).symm }
  · rintro ⟨S, hS, hsep⟩
    have hA : ∀ A : Son18.K, S A := by
      intro A
      by_contra hn
      have := hsep (X := A) (Y := A) (⟨rfl⟩, false) (⟨rfl⟩, true) (by
        intro G hG h
        exfalso
        obtain ⟨⟨e⟩, b⟩ := h
        subst e
        exact hn hG)
      have h2 := congrArg Prod.snd this
      simp at h2
    have inj : Function.Injective (fun A : Type => (⟨A, hA A⟩ : S.FullSubcategory)) := by
      intro A B h
      exact congrArg ObjectProperty.FullSubcategory.obj h
    have := hS
    exact not_small_type (small_of_injective inj)
