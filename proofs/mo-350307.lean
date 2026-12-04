import OMAStatements.S_mo_350307
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA350

abbrev G := ℤˣ
abbrev C := Action (Type) G

def Fx (A : C) (x : A.V) : Prop := A.ρ (-1) x = x

theorem comm_apply {A B : C} (f : A ⟶ B) (g : G) (x : A.V) :
    f.hom (A.ρ g x) = B.ρ g (f.hom x) :=
  congrArg (fun m : A.V ⟶ B.V => m x) (f.comm g)

theorem Fx_map {A B : C} (f : A ⟶ B) {x : A.V} (h : Fx A x) : Fx B (f.hom x) := by
  unfold Fx at *
  rw [← comm_apply, h]

theorem rho_mul_apply (A : C) (g h : G) (x : A.V) : A.ρ (g * h) x = A.ρ g (A.ρ h x) := by
  rw [map_mul]; rfl

theorem rho_one_apply (A : C) (x : A.V) : A.ρ 1 x = x := by
  rw [map_one]; rfl

theorem Fx_smul (A : C) (g : G) (x : A.V) : Fx A (A.ρ g x) ↔ Fx A x := by
  unfold Fx
  constructor
  · intro h
    have h2 : A.ρ g⁻¹ (A.ρ (-1) (A.ρ g x)) = A.ρ g⁻¹ (A.ρ g x) := by rw [h]
    rw [← rho_mul_apply, ← rho_mul_apply, ← rho_mul_apply, inv_mul_cancel, rho_one_apply,
      mul_right_comm, inv_mul_cancel, one_mul] at h2
    exact h2
  · intro h
    rw [← rho_mul_apply, mul_comm, rho_mul_apply, h]

def Tobj (A : C) : C where
  V := A.V × Prop
  ρ :=
    { toFun := fun g => TypeCat.ofHom (fun p => (A.ρ g p.1, p.2))
      map_one' := by
        refine ConcreteCategory.hom_ext (C := Type) _ _ (fun p => ?_)
        exact Prod.ext (rho_one_apply A p.1) rfl
      map_mul' := by
        intro g h
        refine ConcreteCategory.hom_ext (C := Type) _ _ (fun p => ?_)
        exact Prod.ext (rho_mul_apply A g h p.1) rfl }

theorem Tobj_rho (A : C) (g : G) (p : A.V × Prop) :
    (Tobj A).ρ g p = (A.ρ g p.1, p.2) := rfl

def Tmap {A B : C} (f : A ⟶ B) : Tobj A ⟶ Tobj B where
  hom := TypeCat.ofHom (fun p => (f.hom p.1, p.2 ∧ (Fx A p.1 ∨ ¬ Fx B (f.hom p.1))))
  comm := by
    intro g
    refine ConcreteCategory.hom_ext (C := Type) _ _ (fun p => ?_)
    refine Prod.ext (comm_apply f g p.1) ?_
    show (p.2 ∧ (Fx A (A.ρ g p.1) ∨ ¬ Fx B (f.hom (A.ρ g p.1)))) =
        (p.2 ∧ (Fx A p.1 ∨ ¬ Fx B (f.hom p.1)))
    rw [comm_apply, Fx_smul, Fx_smul]

theorem Tmap_apply {A B : C} (f : A ⟶ B) (p : A.V × Prop) :
    (Tmap f).hom p = (f.hom p.1, p.2 ∧ (Fx A p.1 ∨ ¬ Fx B (f.hom p.1))) := rfl

theorem Fx_T (A : C) (p : A.V × Prop) : Fx (Tobj A) p ↔ Fx A p.1 := by
  unfold Fx
  rw [Tobj_rho]
  constructor
  · intro h; exact congrArg Prod.fst h
  · intro h; exact Prod.ext h rfl

def TF : C ⥤ C where
  obj := Tobj
  map f := Tmap f
  map_id A := by
    apply Action.hom_ext
    refine ConcreteCategory.hom_ext (C := Type) _ _ (fun p => ?_)
    refine Prod.ext rfl ?_
    show (p.2 ∧ (Fx A p.1 ∨ ¬ Fx A p.1)) = p.2
    exact propext ⟨fun h => h.1, fun h => ⟨h, Classical.em _⟩⟩
  map_comp {X Y Z} f g := by
    apply Action.hom_ext
    refine ConcreteCategory.hom_ext (C := Type) _ _ (fun p => ?_)
    refine Prod.ext rfl ?_
    show (p.2 ∧ (Fx X p.1 ∨ ¬ Fx Z (g.hom (f.hom p.1)))) =
      ((p.2 ∧ (Fx X p.1 ∨ ¬ Fx Y (f.hom p.1))) ∧ (Fx Y (f.hom p.1) ∨ ¬ Fx Z (g.hom (f.hom p.1))))
    have h1 := @Fx_map _ _ f p.1
    have h2 := @Fx_map _ _ g (f.hom p.1)
    apply propext
    tauto

def etaApp (A : C) : A ⟶ Tobj A where
  hom := TypeCat.ofHom (fun x => (x, False))
  comm := by
    intro g
    rfl

def muApp (A : C) : Tobj (Tobj A) ⟶ Tobj A where
  hom := TypeCat.ofHom (fun q => (q.1.1, q.1.2 ∨ q.2))
  comm := by
    intro g
    rfl

theorem muApp_apply (A : C) (q : (A.V × Prop) × Prop) :
    (muApp A).hom q = (q.1.1, q.1.2 ∨ q.2) := rfl

def TM : CategoryTheory.Monad C where
  toFunctor := TF
  η :=
    { app := etaApp
      naturality := by
        intro X Y f
        apply Action.hom_ext
        refine ConcreteCategory.hom_ext (C := Type) _ _ (fun x => ?_)
        refine Prod.ext rfl ?_
        show False = (False ∧ (Fx X x ∨ ¬ Fx Y (f.hom x)))
        simp }
  μ :=
    { app := muApp
      naturality := by
        intro X Y f
        apply Action.hom_ext
        refine ConcreteCategory.hom_ext (C := Type) _ _ (fun (q : (X.V × Prop) × Prop) => ?_)
        refine Prod.ext rfl ?_
        show ((q.1.2 ∧ (Fx X q.1.1 ∨ ¬ Fx Y (f.hom q.1.1))) ∨
            (q.2 ∧ (Fx (Tobj X) q.1 ∨ ¬ Fx (Tobj Y) ((Tmap f).hom q.1)))) =
          ((q.1.2 ∨ q.2) ∧ (Fx X q.1.1 ∨ ¬ Fx Y (f.hom q.1.1)))
        have e1 : Fx (Tobj X) q.1 ↔ Fx X q.1.1 := Fx_T X q.1
        have e2 : Fx (Tobj Y) ((Tmap f).hom q.1) ↔ Fx Y (f.hom q.1.1) := Fx_T Y _
        apply propext
        tauto }
  assoc := by
    intro X
    apply Action.hom_ext
    refine ConcreteCategory.hom_ext (C := Type) _ _ (fun (q : ((X.V × Prop) × Prop) × Prop) => ?_)
    refine Prod.ext rfl ?_
    show ((q.1.1.2 ∨ q.1.2) ∨ (q.2 ∧ (Fx (Tobj (Tobj X)) q.1 ∨ ¬ Fx (Tobj X) ((muApp X).hom q.1)))) =
      (q.1.1.2 ∨ (q.1.2 ∨ q.2))
    have e1 : Fx (Tobj (Tobj X)) q.1 ↔ Fx X q.1.1.1 := (Fx_T (Tobj X) q.1).trans (Fx_T X q.1.1)
    have e2 : Fx (Tobj X) ((muApp X).hom q.1) ↔ Fx X q.1.1.1 := Fx_T X _
    apply propext
    have := Classical.em (Fx X q.1.1.1)
    tauto
  left_unit := by
    intro X
    apply Action.hom_ext
    refine ConcreteCategory.hom_ext (C := Type) _ _ (fun (q : X.V × Prop) => ?_)
    refine Prod.ext rfl ?_
    show (q.2 ∨ False) = q.2
    simp
  right_unit := by
    intro X
    apply Action.hom_ext
    refine ConcreteCategory.hom_ext (C := Type) _ _ (fun (q : X.V × Prop) => ?_)
    refine Prod.ext rfl ?_
    show (False ∨ (q.2 ∧ (Fx X q.1 ∨ ¬ Fx (Tobj X) (q.1, False)))) = q.2
    have e1 : Fx (Tobj X) (q.1, False) ↔ Fx X q.1 := Fx_T X _
    apply propext
    have := Classical.em (Fx X q.1)
    tauto

theorem mono_of_inj {A B : C} (f : A ⟶ B) (h : Function.Injective f.hom) : Mono f := by
  constructor
  intro Z g k e
  apply Action.hom_ext
  refine ConcreteCategory.hom_ext (C := Type) _ _ (fun z => ?_)
  apply h
  exact congrArg (fun m : Z ⟶ B => m.hom z) e

theorem inj_of_mono {A B : C} (f : A ⟶ B) [Mono f] : Function.Injective f.hom := by
  have : Mono ((Action.forget (Type) G).map f) := inferInstance
  exact (mono_iff_injective _).1 this

def aObj : C where
  V := G
  ρ :=
    { toFun := fun g => TypeCat.ofHom (fun x => g * x)
      map_one' := by
        refine ConcreteCategory.hom_ext (C := Type) _ _ (fun x => ?_)
        exact one_mul x
      map_mul' := by
        intro g h
        refine ConcreteCategory.hom_ext (C := Type) _ _ (fun x => ?_)
        exact mul_assoc g h x }

def bObj : C := ⟨PUnit, 1⟩

def fMap : aObj ⟶ bObj where
  hom := TypeCat.ofHom (fun _ => PUnit.unit)
  comm := by
    intro g
    rfl

def hMap : Tobj aObj ⟶ bObj where
  hom := TypeCat.ofHom (fun _ => PUnit.unit)
  comm := by
    intro g
    rfl

theorem not_Fx_a (g : G) : ¬ Fx aObj g := by
  intro h
  have h1 : (-1 : G) * g = g := h
  have h2 : (-1 : G) = 1 := by
    have := mul_right_cancel (h1.trans (one_mul g).symm)
    exact this
  exact absurd h2 (by decide)

end OMA350

open OMA350 in
theorem OMA.solution : type_of% @OMA.S_mo_350307.main := by
  refine ⟨C, inferInstance, inferInstance, inferInstance, TM, ?_, ?_, ?_, aObj, bObj, fMap,
    ⟨hMap, ?_⟩, ?_⟩
  · intro A
    exact mono_of_inj (etaApp A) (fun x y hxy => congrArg Prod.fst hxy)
  · constructor
    intro X Y f _
    apply mono_of_inj (Tmap f)
    have hf := inj_of_mono f
    have hc : ∀ x : X.V, Fx Y (f.hom x) → Fx X x := by
      intro x hx
      apply hf
      rw [comm_apply]
      exact hx
    rintro ⟨x, P⟩ ⟨y, Q⟩ hpq
    have h1 : f.hom x = f.hom y := congrArg Prod.fst hpq
    have h3 : x = y := hf h1
    subst h3
    have h2 : (P ∧ (Fx X x ∨ ¬ Fx Y (f.hom x))) = (Q ∧ (Fx X x ∨ ¬ Fx Y (f.hom x))) :=
      congrArg Prod.snd hpq
    refine Prod.ext rfl ?_
    apply propext
    have e := Classical.em (Fx Y (f.hom x))
    have c1 := hc x
    have hi := h2.to_iff
    show P ↔ Q
    tauto
  · have : TM.toFunctor.Faithful := by
      constructor
      intro X Y f g hfg
      apply Action.hom_ext
      refine ConcreteCategory.hom_ext (C := Type) _ _ (fun x => ?_)
      exact congrArg (fun m : Tobj X ⟶ Tobj Y => (m.hom (x, False)).1) hfg
    infer_instance
  · apply Action.hom_ext
    refine ConcreteCategory.hom_ext (C := Type) _ _ (fun (p : G × Prop) => ?_)
    refine Prod.ext rfl ?_
    show False = (p.2 ∧ (Fx aObj p.1 ∨ ¬ Fx bObj PUnit.unit))
    have h1 := not_Fx_a p.1
    have h2 : Fx bObj PUnit.unit := rfl
    apply propext
    tauto
  · rintro ⟨c, hiso, g, k, -⟩
    have h1 : IsIso ((Action.forget (Type) G).map (TM.η.app c)) := inferInstance
    have h2 := ((isIso_iff_bijective _).1 h1).2
    obtain ⟨y, hy⟩ := h2 (g.hom (1 : G), True)
    have h3 : False = True := congrArg Prod.snd hy
    exact h3 ▸ trivial
