import OMAStatements.S_mo_512584
import Mathlib

open CategoryTheory

namespace Son512584

inductive P
  | c : ℕ → P
  | t : P

def toS : P → ℕ ⊕ Unit
  | P.c n => Sum.inl n
  | P.t => Sum.inr ()

instance : Preorder P := Preorder.lift toS

lemma le_cc {n m : ℕ} : P.c n ≤ P.c m ↔ n ≤ m :=
  (Sum.inl_le_inl_iff : (Sum.inl n : ℕ ⊕ Unit) ≤ Sum.inl m ↔ n ≤ m)

lemma not_le_ct {n : ℕ} : ¬ P.c n ≤ P.t :=
  (Sum.not_inl_le_inr : ¬ (Sum.inl n : ℕ ⊕ Unit) ≤ Sum.inr ())

lemma not_le_tc {n : ℕ} : ¬ P.t ≤ P.c n :=
  (Sum.not_inr_le_inl : ¬ (Sum.inr () : ℕ ⊕ Unit) ≤ Sum.inl n)

lemma le_tt : P.t ≤ P.t := le_rfl

def Fb : P → P
  | P.c n => P.c (n+1)
  | P.t => P.t

lemma Fb_ge (x : P) : x ≤ Fb x := by
  rcases x with n | u
  · exact le_cc.2 (Nat.le_succ n)
  · exact le_tt

lemma Fb_mono {x y : P} (h : x ≤ y) : Fb x ≤ Fb y := by
  rcases x with n | u <;> rcases y with m | v
  · exact le_cc.2 (Nat.succ_le_succ (le_cc.1 h))
  · exact absurd h not_le_ct
  · exact absurd h not_le_tc
  · exact le_tt

def Fo (i : Fin 2) (x : P) : P := if i.val = 0 then x else Fb x

lemma Fo_mono {i j : Fin 2} {x y : P} (hi : i ≤ j) (hx : x ≤ y) : Fo i x ≤ Fo j y := by
  unfold Fo
  have hi' : i.val ≤ j.val := hi
  by_cases h1 : i.val = 0 <;> by_cases h2 : j.val = 0 <;> simp only [h1, h2, if_true, if_false]
  · exact hx
  · exact hx.trans (Fb_ge y)
  · omega
  · exact Fb_mono hx

lemma hom_eq {x y : P} (f g : x ⟶ y) : f = g := Subsingleton.elim f g

def FF : Fin 2 × P ⥤ P where
  obj p := Fo p.1 p.2
  map {p q} f := homOfLE (Fo_mono (leOfHom f.1) (leOfHom f.2))
  map_id _ := hom_eq _ _
  map_comp _ _ := hom_eq _ _

def Mfun : Fin 2 ⥤ P := (Functor.const _).obj P.t

lemma Fo_t (i : Fin 2) : Fo i P.t = P.t := by
  unfold Fo; split_ifs <;> rfl

def M : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor FF) where
  a := Mfun
  str :=
    { app := fun i => homOfLE (le_of_eq (Fo_t i))
      naturality := fun _ _ _ => hom_eq _ _ }

lemma N_one (N : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor FF)) :
    N.a.obj 1 = P.t := by
  have h : Fb (N.a.obj 1) ≤ N.a.obj 1 := leOfHom (N.str.app 1)
  generalize N.a.obj 1 = x at h
  rcases x with n | u
  · exact absurd (le_cc.1 h) (by simp [Fb])
  · rfl

lemma N_obj (N : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor FF)) (i : Fin 2) :
    N.a.obj i = P.t := by
  have h1 := N_one N
  have hle : i ≤ 1 := by
    have : i.val < 2 := i.2
    show i.val ≤ 1
    omega
  have h : N.a.obj i ≤ N.a.obj 1 := leOfHom (N.a.map (homOfLE hle))
  rw [h1] at h
  generalize N.a.obj i = x at h ⊢
  rcases x with n | u
  · exact absurd h not_le_ct
  · rfl

theorem Minit : Nonempty (Limits.IsInitial M) := by
  refine ⟨Limits.IsInitial.ofUniqueHom (fun N => ?_) (fun N f => ?_)⟩
  · exact
      { f := { app := fun i => eqToHom (N_obj N i).symm, naturality := fun _ _ _ => hom_eq _ _ }
        h := NatTrans.ext (funext fun i => hom_eq _ _) }
  · apply Endofunctor.Algebra.Hom.ext
    exact NatTrans.ext (funext fun i => hom_eq _ _)

end Son512584

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := by
  intro h
  obtain ⟨hi⟩ := (h (Fin 2) Son512584.P Son512584.FF Son512584.M).1 Son512584.Minit 0
  let N : Endofunctor.Algebra (OMA.S_mo_512584.pointwiseEndofunctor Son512584.FF 0) :=
    { a := Son512584.P.c 0
      str := homOfLE (le_of_eq (by simp [OMA.S_mo_512584.pointwiseEndofunctor, Son512584.FF, Son512584.Fo])) }
  have hle : Son512584.P.t ≤ Son512584.P.c 0 := leOfHom (hi.to N).f
  exact Son512584.not_le_tc hle
