import OMAStatements.S_mo_312051
import Mathlib

open CategoryTheory

structure OMA.K312 : Type 1 where
  as : Type

instance OMA.catK312 : Category.{0} OMA.K312 where
  Hom X Y := { _b : Bool // X = Y }
  id X := ⟨false, rfl⟩
  comp f g := ⟨xor f.1 g.1, f.2.trans g.2⟩
  id_comp f := Subtype.ext (by simp)
  comp_id f := Subtype.ext (by simp)
  assoc f g h := Subtype.ext (by simp)

def OMA.U312 : OMA.K312 ⥤ Type where
  obj _ := Bool
  map f := TypeCat.ofHom (fun x => xor f.1 x)
  map_id X := by
    ext x
    show xor false x = x
    simp
  map_comp f g := by
    ext x
    show xor (xor f.1 g.1) x = xor g.1 (xor f.1 x)
    cases f.1 <;> cases g.1 <;> cases x <;> rfl

theorem OMA.U312_map {X Y : OMA.K312} (f : X ⟶ Y) (x : Bool) :
    OMA.U312.map f x = xor f.1 x := rfl

theorem OMA.solution : type_of% @OMA.S_mo_312051.main := by
  refine ⟨OMA.K312, OMA.catK312, OMA.U312, ?_, ?_, ?_, ?_⟩
  · constructor
    intro X Y f g h
    apply Subtype.ext
    have := congrArg (fun m : OMA.U312.obj X ⟶ OMA.U312.obj Y => m false) h
    simp only [OMA.U312_map] at this
    have h2 : ∀ a b : Bool, xor a false = xor b false → a = b := by decide
    exact h2 _ _ this
  · constructor
    intro X Y f _
    refine ⟨⟨⟨f.1, f.2.symm⟩, Subtype.ext ?_, Subtype.ext ?_⟩⟩
    · show xor f.1 f.1 = false
      simp
    · show xor f.1 f.1 = false
      simp
  · intro J _ _
    constructor
    intro F
    constructor
    intro c hc
    rw [Limits.Types.isLimit_iff]
    intro s hs
    obtain ⟨j0⟩ := (inferInstance : Nonempty J)
    have hmap : ∀ {j : J} (b : Bool), (OMA.U312.mapCone c).π.app j b = xor (c.π.app j).1 b :=
      fun b => OMA.U312_map _ b
    have hsec : ∀ {j j' : J} (u : j ⟶ j'), xor (F.map u).1 (s j) = s j' := fun u => hs u
    have hnat : ∀ {j j' : J} (u : j ⟶ j'), xor (c.π.app j).1 (F.map u).1 = (c.π.app j').1 := by
      intro j j' u
      have := c.w u
      exact congrArg Subtype.val this
    refine ⟨xor (c.π.app j0).1 (s j0), ?_, ?_⟩
    · intro j
      rw [hmap]
      refine induct_on_objects {j | xor (c.π.app j).1 (xor (c.π.app j0).1 (s j0)) = s j} (j₀ := j0) ?_ ?_ j
      · have h2 : ∀ a b : Bool, xor a (xor a b) = b := by decide
        exact h2 _ _
      · intro j1 j2 u
        show xor _ _ = s j1 ↔ xor _ _ = s j2
        rw [← hsec u, ← hnat u]
        have h4 : ∀ a b d e : Bool, (xor a d = e ↔ xor (xor a b) d = xor b e) := by decide
        exact h4 _ _ _ _
    · intro y hy
      have := hy j0
      have h3 := hmap (j := j0) y
      rw [h3] at this
      rw [← this]
      have h2 : ∀ a b : Bool, b = xor a (xor a b) := by decide
      exact h2 _ _
  · rintro ⟨S, hsmall, hsep⟩
    have hall : ∀ X : OMA.K312, S X := by
      intro X
      by_contra hX
      have := hsep (⟨false, rfl⟩ : X ⟶ X) (⟨true, rfl⟩ : X ⟶ X) (by
        intro G hG h
        exact absurd (h.2 ▸ hG) hX)
      exact Bool.false_ne_true (congrArg Subtype.val this)
    have : Small.{0} Type :=
      small_of_injective (f := fun T : Type => (⟨⟨T⟩, hall _⟩ : S.FullSubcategory)) (by
        intro a b hab
        have := congrArg (fun z : S.FullSubcategory => z.obj.as) hab
        exact this)
    exact not_small_type.{0, 0} this
