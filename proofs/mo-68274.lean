import OMAStatements.S_mo_68274
import Mathlib

open TensorProduct


namespace SonH

abbrev F := FreeAlgebra ℂ (Fin 4)
def gF : F := FreeAlgebra.ι ℂ 0
def xF : F := FreeAlgebra.ι ℂ 1
def y1F : F := FreeAlgebra.ι ℂ 2
def y2F : F := FreeAlgebra.ι ℂ 3

def relSet : Set F :=
  {gF^4 - 1, gF*xF + xF*gF, gF*y1F + y1F*gF, gF*y2F + y2F*gF, xF*xF - (1 - gF*gF),
   y1F*y1F, y2F*y2F, xF*y1F + y1F*xF, xF*y2F + y2F*xF, y1F*y2F + y2F*y1F}

inductive Rel : F → F → Prop
  | mk (r : F) (h : r ∈ relSet) : Rel r 0

def H : Type := RingQuot Rel

noncomputable instance : Ring H := inferInstanceAs (Ring (RingQuot Rel))
noncomputable instance : Algebra ℂ H := inferInstanceAs (Algebra ℂ (RingQuot Rel))

noncomputable def mkH : F →ₐ[ℂ] H := RingQuot.mkAlgHom ℂ Rel

noncomputable def g : H := mkH gF
noncomputable def x : H := mkH xF
noncomputable def y1 : H := mkH y1F
noncomputable def y2 : H := mkH y2F

structure Rels {B : Type*} [Ring B] (G X Y1 Y2 : B) : Prop where
  g4 : G^4 = 1
  gx : G*X + X*G = 0
  gy1 : G*Y1 + Y1*G = 0
  gy2 : G*Y2 + Y2*G = 0
  xx : X*X = 1 - G*G
  y1y1 : Y1*Y1 = 0
  y2y2 : Y2*Y2 = 0
  xy1 : X*Y1 + Y1*X = 0
  xy2 : X*Y2 + Y2*X = 0
  y1y2 : Y1*Y2 + Y2*Y1 = 0

section
variable {B : Type*} [Ring B] [Algebra ℂ B]

noncomputable def liftH (G X Y1 Y2 : B) (h : Rels G X Y1 Y2) : H →ₐ[ℂ] B :=
  (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ ![G, X, Y1, Y2], by
    intro a b hab
    cases hab with
    | mk hr =>
    simp only [relSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [gF, xF, y1F, y2F]
    · exact sub_eq_zero.2 h.g4
    · exact h.gx
    · exact h.gy1
    · exact h.gy2
    · exact sub_eq_zero.2 h.xx
    · exact h.y1y1
    · exact h.y2y2
    · exact h.xy1
    · exact h.xy2
    · exact h.y1y2⟩ : RingQuot Rel →ₐ[ℂ] B)



lemma rel_zero (r : F) (hr : r ∈ relSet) : mkH r = 0 := by
  have := RingQuot.mkAlgHom_rel ℂ (Rel.mk r hr)
  rw [map_zero] at this
  exact this

theorem relsH : Rels g x y1 y2 where
  g4 := by
    have := rel_zero (gF^4 - 1) (by simp [relSet]); simpa [g, sub_eq_zero] using this
  gx := by
    have := rel_zero (gF*xF + xF*gF) (by simp [relSet]); simpa [g, x] using this
  gy1 := by
    have := rel_zero (gF*y1F + y1F*gF) (by simp [relSet]); simpa [g, y1] using this
  gy2 := by
    have := rel_zero (gF*y2F + y2F*gF) (by simp [relSet]); simpa [g, y2] using this
  xx := by
    have := rel_zero (xF*xF - (1 - gF*gF)) (by simp [relSet]); simpa [g, x, sub_eq_zero] using this
  y1y1 := by
    have := rel_zero (y1F*y1F) (by simp [relSet]); simpa [y1] using this
  y2y2 := by
    have := rel_zero (y2F*y2F) (by simp [relSet]); simpa [y2] using this
  xy1 := by
    have := rel_zero (xF*y1F + y1F*xF) (by simp [relSet]); simpa [x, y1] using this
  xy2 := by
    have := rel_zero (xF*y2F + y2F*xF) (by simp [relSet]); simpa [x, y2] using this
  y1y2 := by
    have := rel_zero (y1F*y2F + y2F*y1F) (by simp [relSet]); simpa [y1, y2] using this

theorem liftH_mk (G X Y1 Y2 : B) (h : Rels G X Y1 Y2) (a : F) :
    liftH G X Y1 Y2 h (mkH a) = FreeAlgebra.lift ℂ ![G, X, Y1, Y2] a := by
  first
  | exact RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _
  | rfl

theorem liftH_g (G X Y1 Y2 : B) (h : Rels G X Y1 Y2) : liftH G X Y1 Y2 h g = G := by
  rw [g, liftH_mk]; simp [gF]
theorem liftH_x (G X Y1 Y2 : B) (h : Rels G X Y1 Y2) : liftH G X Y1 Y2 h x = X := by
  rw [x, liftH_mk]; simp [xF]
theorem liftH_y1 (G X Y1 Y2 : B) (h : Rels G X Y1 Y2) : liftH G X Y1 Y2 h y1 = Y1 := by
  rw [y1, liftH_mk]; simp [y1F]
theorem liftH_y2 (G X Y1 Y2 : B) (h : Rels G X Y1 Y2) : liftH G X Y1 Y2 h y2 = Y2 := by
  rw [y2, liftH_mk]; simp [y2F]

theorem mkH_surj : Function.Surjective mkH := RingQuot.mkAlgHom_surjective ℂ Rel

theorem H_ext {B : Type*} [Semiring B] [Algebra ℂ B] {f f' : H →ₐ[ℂ] B} (h1 : f g = f' g)
    (h2 : f x = f' x) (h3 : f y1 = f' y1) (h4 : f y2 = f' y2) : f = f' := by
  have : f.comp mkH = f'.comp mkH := by
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  ext a
  obtain ⟨b, rfl⟩ := mkH_surj a
  exact DFunLike.congr_fun this b

theorem H_induction {P : H → Prop} (hg : P g) (hx : P x) (hy1 : P y1) (hy2 : P y2)
    (hc : ∀ r : ℂ, P (algebraMap ℂ H r)) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) : ∀ a, P a := by
  intro a
  obtain ⟨a, rfl⟩ := mkH_surj a
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact hc r
  | grade1 i =>
    fin_cases i
    · exact hg
    · exact hx
    · exact hy1
    · exact hy2
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

end

section Basic

lemma hgx : g*x = -(x*g) := eq_neg_of_add_eq_zero_left relsH.gx
lemma hgy1 : g*y1 = -(y1*g) := eq_neg_of_add_eq_zero_left relsH.gy1
lemma hgy2 : g*y2 = -(y2*g) := eq_neg_of_add_eq_zero_left relsH.gy2
lemma hxy1 : x*y1 = -(y1*x) := eq_neg_of_add_eq_zero_left relsH.xy1
lemma hxy2 : x*y2 = -(y2*x) := eq_neg_of_add_eq_zero_left relsH.xy2
lemma hy1y2 : y1*y2 = -(y2*y1) := eq_neg_of_add_eq_zero_left relsH.y1y2
lemma hxx : x*x = 1 - g*g := relsH.xx
lemma hy1y1 : y1*y1 = 0 := relsH.y1y1
lemma hy2y2 : y2*y2 = 0 := relsH.y2y2
lemma hg4 : g^4 = 1 := relsH.g4

lemma skew_anti (u v : H) (hu : g*u = -(u*g)) (hv : g*v = -(v*g)) :
    (u ⊗ₜ[ℂ] (1:H) + g ⊗ₜ u) * (v ⊗ₜ (1:H) + g ⊗ₜ v) + (v ⊗ₜ (1:H) + g ⊗ₜ v) * (u ⊗ₜ (1:H) + g ⊗ₜ u)
      = (u*v+v*u) ⊗ₜ (1:H) + (g*g) ⊗ₜ (u*v+v*u) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hu, hv,
    neg_tmul, tmul_neg, add_tmul, tmul_add]
  abel

lemma skew_sq (u : H) (hu : g*u = -(u*g)) :
    (u ⊗ₜ[ℂ] (1:H) + g ⊗ₜ u) * (u ⊗ₜ (1:H) + g ⊗ₜ u)
      = (u*u) ⊗ₜ (1:H) + (g*g) ⊗ₜ (u*u) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hu,
    neg_tmul, tmul_neg, add_tmul, tmul_add]
  abel

lemma skew_g (u : H) (hu : g*u = -(u*g)) :
    (g ⊗ₜ[ℂ] g) * (u ⊗ₜ (1:H) + g ⊗ₜ u) + (u ⊗ₜ (1:H) + g ⊗ₜ u) * (g ⊗ₜ g) = 0 := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hu,
    neg_tmul, tmul_neg, add_tmul, tmul_add]
  abel

noncomputable def dg : H ⊗[ℂ] H := g ⊗ₜ g
noncomputable def dx : H ⊗[ℂ] H := x ⊗ₜ (1:H) + g ⊗ₜ x
noncomputable def dy1 : H ⊗[ℂ] H := y1 ⊗ₜ (1:H) + g ⊗ₜ y1
noncomputable def dy2 : H ⊗[ℂ] H := y2 ⊗ₜ (1:H) + g ⊗ₜ y2

theorem dRels : Rels dg dx dy1 dy2 where
  g4 := by rw [dg, Algebra.TensorProduct.tmul_pow, hg4, Algebra.TensorProduct.one_def]
  gx := skew_g x hgx
  gy1 := skew_g y1 hgy1
  gy2 := skew_g y2 hgy2
  xx := by
    have := skew_sq x hgx
    show (x ⊗ₜ[ℂ] (1:H) + g ⊗ₜ x) * (x ⊗ₜ (1:H) + g ⊗ₜ x) = _
    rw [this, hxx]
    simp only [dg, Algebra.TensorProduct.tmul_mul_tmul, sub_tmul, tmul_sub,
      Algebra.TensorProduct.one_def]
    abel
  y1y1 := by
    show (y1 ⊗ₜ[ℂ] (1:H) + g ⊗ₜ y1) * (y1 ⊗ₜ (1:H) + g ⊗ₜ y1) = _
    rw [skew_sq y1 hgy1, hy1y1]; simp
  y2y2 := by
    show (y2 ⊗ₜ[ℂ] (1:H) + g ⊗ₜ y2) * (y2 ⊗ₜ (1:H) + g ⊗ₜ y2) = _
    rw [skew_sq y2 hgy2, hy2y2]; simp
  xy1 := by
    show (x ⊗ₜ[ℂ] (1:H) + g ⊗ₜ x) * (y1 ⊗ₜ (1:H) + g ⊗ₜ y1) + (y1 ⊗ₜ (1:H) + g ⊗ₜ y1) * (x ⊗ₜ (1:H) + g ⊗ₜ x) = _
    rw [skew_anti x y1 hgx hgy1, relsH.xy1]; simp
  xy2 := by
    show (x ⊗ₜ[ℂ] (1:H) + g ⊗ₜ x) * (y2 ⊗ₜ (1:H) + g ⊗ₜ y2) + (y2 ⊗ₜ (1:H) + g ⊗ₜ y2) * (x ⊗ₜ (1:H) + g ⊗ₜ x) = _
    rw [skew_anti x y2 hgx hgy2, relsH.xy2]; simp
  y1y2 := by
    show (y1 ⊗ₜ[ℂ] (1:H) + g ⊗ₜ y1) * (y2 ⊗ₜ (1:H) + g ⊗ₜ y2) + (y2 ⊗ₜ (1:H) + g ⊗ₜ y2) * (y1 ⊗ₜ (1:H) + g ⊗ₜ y1) = _
    rw [skew_anti y1 y2 hgy1 hgy2, relsH.y1y2]; simp

theorem eRels : Rels (1:ℂ) (0:ℂ) (0:ℂ) (0:ℂ) where
  g4 := by simp
  gx := by simp
  gy1 := by simp
  gy2 := by simp
  xx := by simp
  y1y1 := by simp
  y2y2 := by simp
  xy1 := by simp
  xy2 := by simp
  y1y2 := by simp

noncomputable def dcomul : H →ₐ[ℂ] H ⊗[ℂ] H := liftH dg dx dy1 dy2 dRels
noncomputable def dcounit : H →ₐ[ℂ] ℂ := liftH 1 0 0 0 eRels

@[simp] lemma dcomul_g : dcomul g = g ⊗ₜ g := liftH_g _ _ _ _ _
@[simp] lemma dcomul_x : dcomul x = x ⊗ₜ (1:H) + g ⊗ₜ x := liftH_x _ _ _ _ _
@[simp] lemma dcomul_y1 : dcomul y1 = y1 ⊗ₜ (1:H) + g ⊗ₜ y1 := liftH_y1 _ _ _ _ _
@[simp] lemma dcomul_y2 : dcomul y2 = y2 ⊗ₜ (1:H) + g ⊗ₜ y2 := liftH_y2 _ _ _ _ _
@[simp] lemma dcounit_g : dcounit g = 1 := liftH_g _ _ _ _ _
@[simp] lemma dcounit_x : dcounit x = 0 := liftH_x _ _ _ _ _
@[simp] lemma dcounit_y1 : dcounit y1 = 0 := liftH_y1 _ _ _ _ _
@[simp] lemma dcounit_y2 : dcounit y2 = 0 := liftH_y2 _ _ _ _ _

theorem h_coassoc : (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).toAlgHom.comp
      ((Algebra.TensorProduct.map dcomul (.id ℂ H)).comp dcomul)
      = (Algebra.TensorProduct.map (.id ℂ H) dcomul).comp dcomul := by
  apply H_ext <;>
  simp [add_tmul, tmul_add, add_assoc] <;> rfl

theorem h_rTensor : (Algebra.TensorProduct.map dcounit (.id ℂ H)).comp dcomul
      = (Algebra.TensorProduct.lid ℂ H).symm := by
  apply H_ext <;> simp

theorem h_lTensor : (Algebra.TensorProduct.map (.id ℂ H) dcounit).comp dcomul
      = (Algebra.TensorProduct.rid ℂ ℂ H).symm := by
  apply H_ext <;> simp

noncomputable instance instBialgebra : Bialgebra ℂ H :=
  Bialgebra.ofAlgHom dcomul dcounit h_coassoc h_rTensor h_lTensor

end Basic

section Antipode

open MulOpposite

lemma gu_assoc (u : H) (hu : g*u = -(u*g)) (r : H) : g*(u*r) = -(u*(g*r)) := by
  rw [← mul_assoc, hu, neg_mul, mul_assoc]

lemma g3_comm (u : H) (hu : g*u = -(u*g)) : g^3*u = -(u*g^3) := by
  have e3 : g^3 = g*(g*g) := by noncomm_ring
  have : g^3*u = g*(g*(g*u)) := by noncomm_ring
  rw [this, e3]
  simp only [hu, mul_neg, gu_assoc u hu, neg_neg]

lemma u_g3 (u : H) (hu : g*u = -(u*g)) : u*g^3 = -(g^3*u) := by
  rw [g3_comm u hu, neg_neg]

lemma u_g3_assoc (u : H) (hu : g*u = -(u*g)) (r : H) : u*(g^3*r) = -(g^3*(u*r)) := by
  rw [← mul_assoc, u_g3 u hu, neg_mul, mul_assoc]

lemma g3g3 : g^3*g^3 = g*g := by
  have : g^3*g^3 = g^4*(g*g) := by noncomm_ring
  rw [this, hg4, one_mul]

lemma gggg : g*g*(g*g) = 1 := by
  have : g*g*(g*g) = g^4 := by noncomm_ring
  rw [this, hg4]

lemma g3g3_assoc (r : H) : g^3*(g^3*r) = (g*g)*r := by
  rw [← mul_assoc, g3g3]

lemma sq_pair (u v : H) (hu : g*u = -(u*g)) :
    (g^3*u)*(g^3*v) = -((g*g)*(u*v)) := by
  rw [mul_assoc, u_g3_assoc u hu, mul_neg, g3g3_assoc]

lemma pair_rel (u v : H) (hu : g*u = -(u*g)) (hv : g*v = -(v*g)) (h : u*v + v*u = 0) :
    (-(g^3*u))*(-(g^3*v)) + (-(g^3*v))*(-(g^3*u)) = 0 := by
  rw [neg_mul_neg, neg_mul_neg, sq_pair u v hu, sq_pair v u hv, ← neg_add, ← mul_add, h, mul_zero,
    neg_zero]

theorem sRelsH : Rels (g^3) (-(g^3*x)) (-(g^3*y1)) (-(g^3*y2)) where
  g4 := by rw [← pow_mul, mul_comm, pow_mul, hg4, one_pow]
  gx := by
    have := u_g3_assoc x hgx
    simp [mul_assoc, u_g3 x hgx]
  gy1 := by simp [mul_assoc, u_g3 y1 hgy1]
  gy2 := by simp [mul_assoc, u_g3 y2 hgy2]
  xx := by
    rw [neg_mul_neg, mul_assoc, u_g3_assoc x hgx, mul_neg, g3g3_assoc, hxx, mul_sub, mul_one]
    have : g*g*(g*g) = 1 := gggg
    rw [g3g3]
    simp [mul_assoc, this]
  y1y1 := by
    rw [neg_mul_neg, mul_assoc, u_g3_assoc y1 hgy1, mul_neg, hy1y1]; simp
  y2y2 := by
    rw [neg_mul_neg, mul_assoc, u_g3_assoc y2 hgy2, mul_neg, hy2y2]; simp
  xy1 := pair_rel x y1 hgx hgy1 relsH.xy1
  xy2 := pair_rel x y2 hgx hgy2 relsH.xy2
  y1y2 := pair_rel y1 y2 hgy1 hgy2 relsH.y1y2

theorem Rels.op {A B C D : H} (h : Rels A B C D) : Rels (op A) (op B) (op C) (op D) where
  g4 := by rw [← op_pow, h.g4, op_one]
  gx := by
    have := h.gx; rw [add_comm] at this
    rw [← op_mul, ← op_mul, ← op_add, this, op_zero]
  gy1 := by
    have := h.gy1; rw [add_comm] at this
    rw [← op_mul, ← op_mul, ← op_add, this, op_zero]
  gy2 := by
    have := h.gy2; rw [add_comm] at this
    rw [← op_mul, ← op_mul, ← op_add, this, op_zero]
  xx := by rw [← op_mul, ← op_mul, h.xx, op_sub, op_one]
  y1y1 := by rw [← op_mul, h.y1y1, op_zero]
  y2y2 := by rw [← op_mul, h.y2y2, op_zero]
  xy1 := by
    have := h.xy1; rw [add_comm] at this
    rw [← op_mul, ← op_mul, ← op_add, this, op_zero]
  xy2 := by
    have := h.xy2; rw [add_comm] at this
    rw [← op_mul, ← op_mul, ← op_add, this, op_zero]
  y1y2 := by
    have := h.y1y2; rw [add_comm] at this
    rw [← op_mul, ← op_mul, ← op_add, this, op_zero]

noncomputable def Sop : H →ₐ[ℂ] Hᵐᵒᵖ :=
  liftH (op (g^3)) (op (-(g^3*x))) (op (-(g^3*y1))) (op (-(g^3*y2))) sRelsH.op

noncomputable def S : H →ₗ[ℂ] H :=
  (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ Sop.toLinearMap

lemma S_apply (a : H) : S a = (Sop a).unop := rfl
lemma S_mul (a b : H) : S (a*b) = S b * S a := by simp [S_apply]
lemma S_one : S 1 = 1 := by simp [S_apply]
@[simp] lemma S_g : S g = g^3 := by simp [S_apply, Sop, liftH_g]
@[simp] lemma S_x : S x = -(g^3*x) := by simp [S_apply, Sop, liftH_x]
@[simp] lemma S_y1 : S y1 = -(g^3*y1) := by simp [S_apply, Sop, liftH_y1]
@[simp] lemma S_y2 : S y2 = -(g^3*y2) := by simp [S_apply, Sop, liftH_y2]

end Antipode

section Hopf

lemma comul_eq (a : H) : Coalgebra.comul (R := ℂ) a = dcomul a := rfl
lemma counit_eq (a : H) : Coalgebra.counit (R := ℂ) a = dcounit a := rfl

noncomputable def M' : H ⊗[ℂ] H →ₗ[ℂ] H := LinearMap.mul' ℂ H ∘ₗ S.rTensor H
noncomputable def N' : H ⊗[ℂ] H →ₗ[ℂ] H := LinearMap.mul' ℂ H ∘ₗ S.lTensor H

lemma M'_tmul (a b : H) : M' (a ⊗ₜ b) = S a * b := by simp [M']
lemma N'_tmul (a b : H) : N' (a ⊗ₜ b) = a * S b := by simp [N']

noncomputable def T : H ⊗[ℂ] H →ₗ[ℂ] H →ₗ[ℂ] H :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun b b' => LinearMap.mulLeft ℂ (S b) ∘ₗ LinearMap.mulRight ℂ b')
    (by intros; ext; simp [add_mul])
    (by intros; ext; simp [smul_mul_assoc])
    (by intros; ext; simp [mul_add])
    (by intros; ext; simp [mul_smul_comm]))

noncomputable def T2 : H ⊗[ℂ] H →ₗ[ℂ] H →ₗ[ℂ] H :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun a a' => LinearMap.mulLeft ℂ a ∘ₗ LinearMap.mulRight ℂ (S a'))
    (by intros; ext; simp [add_mul])
    (by intros; ext; simp [smul_mul_assoc])
    (by intros; ext; simp [mul_add])
    (by intros; ext; simp [mul_smul_comm]))

lemma T_tmul (b b' c : H) : T (b ⊗ₜ b') c = S b * c * b' := by simp [T, mul_assoc]
lemma T2_tmul (b b' c : H) : T2 (b ⊗ₜ b') c = b * c * S b' := by simp [T2, mul_assoc]

lemma M'_mul (t u : H ⊗[ℂ] H) : M' (t*u) = T u (M' t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a a' =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul b b' =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, M'_tmul, T_tmul, S_mul, mul_assoc]
    | add u v hu hv => simp [mul_add, hu, hv]
  | add t s ht hs => simp [add_mul, ht, hs]

lemma N'_mul (t u : H ⊗[ℂ] H) : N' (t*u) = T2 t (N' u) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a a' =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul b b' =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, N'_tmul, T2_tmul, S_mul, mul_assoc]
    | add u v hu hv => simp [mul_add, hu, hv]
  | add t s ht hs => simp [add_mul, ht, hs]

lemma T_one (u : H ⊗[ℂ] H) : T u 1 = M' u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [T_tmul, M'_tmul]
  | add u v hu hv => simp [hu, hv]

lemma T2_one (u : H ⊗[ℂ] H) : T2 u 1 = N' u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [T2_tmul, N'_tmul]
  | add u v hu hv => simp [hu, hv]

def Pr (a : H) : Prop :=
  M' (Coalgebra.comul (R := ℂ) a) = algebraMap ℂ H (Coalgebra.counit (R := ℂ) a)
def Pl (a : H) : Prop :=
  N' (Coalgebra.comul (R := ℂ) a) = algebraMap ℂ H (Coalgebra.counit (R := ℂ) a)

lemma g3g : g^3*g = 1 := by rw [← pow_succ, hg4]
lemma gg3 : g*g^3 = 1 := by rw [← pow_succ', hg4]
lemma gg3_assoc (r : H) : g*(g^3*r) = r := by rw [← mul_assoc, gg3, one_mul]

lemma Pr_mul (a b : H) (ha : Pr a) (hb : Pr b) : Pr (a*b) := by
  unfold Pr at *
  rw [Bialgebra.comul_mul, M'_mul, ha, Algebra.algebraMap_eq_smul_one, map_smul, T_one, hb,
    Bialgebra.counit_mul]
  simp [Algebra.algebraMap_eq_smul_one, smul_smul]

lemma Pl_mul (a b : H) (ha : Pl a) (hb : Pl b) : Pl (a*b) := by
  unfold Pl at *
  rw [Bialgebra.comul_mul, N'_mul, hb, Algebra.algebraMap_eq_smul_one, map_smul, T2_one, ha,
    Bialgebra.counit_mul]
  simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]

lemma Pr_all : ∀ a : H, Pr a := by
  apply H_induction
  · simp [Pr, comul_eq, counit_eq, M'_tmul, g3g]
  · simp [Pr, comul_eq, counit_eq, M'_tmul]
  · simp [Pr, comul_eq, counit_eq, M'_tmul]
  · simp [Pr, comul_eq, counit_eq, M'_tmul]
  · intro r
    simp [Pr, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, M'_tmul, S_one]
  · intro a b ha hb
    unfold Pr at *
    simp [ha, hb]
  · exact Pr_mul

lemma Pl_all : ∀ a : H, Pl a := by
  apply H_induction
  · simp [Pl, comul_eq, counit_eq, N'_tmul, gg3]
  · simp [Pl, comul_eq, counit_eq, N'_tmul, S_one, gg3_assoc]
  · simp [Pl, comul_eq, counit_eq, N'_tmul, S_one, gg3_assoc]
  · simp [Pl, comul_eq, counit_eq, N'_tmul, S_one, gg3_assoc]
  · intro r
    simp [Pl, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, N'_tmul, S_one]
  · intro a b ha hb
    unfold Pl at *
    simp [ha, hb]
  · exact Pl_mul

noncomputable instance instHopf : HopfAlgebra ℂ H :=
  { instBialgebra with
    antipode := S
    mul_antipode_rTensor_comul := LinearMap.ext (fun a => Pr_all a)
    mul_antipode_lTensor_comul := LinearMap.ext (fun a => Pl_all a) }

end Hopf

section FD

lemma comm_pow (u v : H) (huv : u*v = -(v*u)) (n : ℕ) :
    u*v^n = (-1:ℂ)^n • (v^n*u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc u*v^(n+1) = (u*v^n)*v := by rw [pow_succ v n, mul_assoc]
    _ = ((-1:ℂ)^n • (v^n*u))*v := by rw [ih]
    _ = (-1:ℂ)^n • (v^n*(u*v)) := by rw [smul_mul_assoc, mul_assoc]
    _ = (-1:ℂ)^n • (v^n*(-(v*u))) := by rw [huv]
    _ = (-1:ℂ)^(n+1) • (v^(n+1)*u) := by
      rw [mul_neg, ← mul_assoc, ← pow_succ, smul_neg, pow_succ (-1:ℂ) n, mul_neg_one, neg_smul]

lemma pass (u v : H) (huv : u*v = -(v*u)) (n : ℕ) (r : H) :
    u*(v^n*r) = (-1:ℂ)^n • (v^n*(u*r)) := by
  rw [← mul_assoc, comm_pow u v huv n, smul_mul_assoc, mul_assoc]

lemma hxg : x*g = -(g*x) := by rw [hgx, neg_neg]
lemma hy1g : y1*g = -(g*y1) := by rw [hgy1, neg_neg]
lemma hy2g : y2*g = -(g*y2) := by rw [hgy2, neg_neg]
lemma hy1x : y1*x = -(x*y1) := by rw [hxy1, neg_neg]
lemma hy2x : y2*x = -(x*y2) := by rw [hxy2, neg_neg]
lemma hy2y1 : y2*y1 = -(y1*y2) := by rw [hy1y2, neg_neg]

noncomputable def mon (a b c d : ℕ) : H := g^a * (x^b * (y1^c * y2^d))

noncomputable def V : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun p : ℕ × ℕ × ℕ × ℕ => mon p.1 p.2.1 p.2.2.1 p.2.2.2)

lemma mon_mem (a b c d : ℕ) : mon a b c d ∈ V :=
  Submodule.subset_span ⟨(a, b, c, d), rfl⟩

lemma g_mon_mem (a b c d : ℕ) : g * mon a b c d ∈ V := by
  have : g * mon a b c d = mon (a+1) b c d := by simp only [mon, pow_succ', mul_assoc]
  rw [this]; exact mon_mem _ _ _ _

lemma x_mon_mem (a b c d : ℕ) : x * mon a b c d ∈ V := by
  simp only [mon]
  rw [pass x g hxg a, ← mul_assoc x (x^b), ← pow_succ' x b]
  exact V.smul_mem _ (mon_mem a (b+1) c d)

lemma y1_mon_mem (a b c d : ℕ) : y1 * mon a b c d ∈ V := by
  simp only [mon]
  rw [pass y1 g hy1g a, pass y1 x hy1x b, ← mul_assoc y1 (y1^c) (y2^d), ← pow_succ' y1 c,
    mul_smul_comm]
  exact V.smul_mem _ (V.smul_mem _ (mon_mem a b (c+1) d))

lemma y2_mon_mem (a b c d : ℕ) : y2 * mon a b c d ∈ V := by
  simp only [mon]
  rw [pass y2 g hy2g a, pass y2 x hy2x b, pass y2 y1 hy2y1 c, ← pow_succ' y2 d]
  simp only [mul_smul_comm]
  exact V.smul_mem _ (V.smul_mem _ (V.smul_mem _ (mon_mem a b c (d+1))))

lemma leftV (t : H) (h : ∀ a b c d, t * mon a b c d ∈ V) : ∀ v ∈ V, t*v ∈ V := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨a, b, c, d⟩, rfl⟩ := hz
    exact h a b c d
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact V.smul_mem r ha

lemma one_mem_V : (1:H) ∈ V := by simpa [mon] using mon_mem 0 0 0 0

lemma V_top : V = ⊤ := by
  have all_left : ∀ a : H, ∀ v ∈ V, a*v ∈ V := by
    apply H_induction (P := fun a => ∀ v ∈ V, a*v ∈ V)
    · exact leftV g g_mon_mem
    · exact leftV x x_mon_mem
    · exact leftV y1 y1_mon_mem
    · exact leftV y2 y2_mon_mem
    · intro r v hv
      rw [← Algebra.smul_def]; exact V.smul_mem r hv
    · intro a b ha hb v hv
      rw [add_mul]; exact add_mem (ha v hv) (hb v hv)
    · intro a b ha hb v hv
      rw [mul_assoc]; exact ha _ (hb v hv)
  refine eq_top_iff.2 (fun a _ => ?_)
  simpa using all_left a 1 one_mem_V

noncomputable def m4 : Fin 4 × Fin 2 × Fin 2 × Fin 2 → H :=
  fun p => mon p.1 p.2.1 p.2.2.1 p.2.2.2

noncomputable def W : Submodule ℂ H := Submodule.span ℂ (Set.range m4)

lemma mon_c (a b c d : ℕ) (hc : 2 ≤ c) : mon a b c d = 0 := by
  have : y1^c = 0 := pow_eq_zero_of_le hc (by rw [sq, hy1y1])
  simp [mon, this]

lemma mon_d (a b c d : ℕ) (hd : 2 ≤ d) : mon a b c d = 0 := by
  have : y2^d = 0 := pow_eq_zero_of_le hd (by rw [sq, hy2y2])
  simp [mon, this]

lemma mon_a (a b c d : ℕ) : mon a b c d = mon (a % 4) b c d := by
  simp only [mon]; rw [pow_eq_pow_mod a hg4]

lemma gg_x : g*g*x = x*(g*g) := by
  rw [mul_assoc, hgx, mul_neg, gu_assoc x hgx, neg_neg]

lemma gg_xpow (n : ℕ) : (g*g)*x^n = x^n*(g*g) :=
  (Commute.pow_right (show Commute (g*g) x from gg_x) n).eq

lemma mon_b2 (a b c d : ℕ) : mon a (b+2) c d = mon a b c d - mon (a+2) b c d := by
  have e : x^(b+2) = x^b - (g*g)*x^b := by
    rw [pow_add, sq, hxx, mul_sub, mul_one, gg_xpow]
  simp only [mon, e, sub_mul, mul_sub, pow_add, sq, mul_assoc]

lemma mon_W : ∀ b a c d : ℕ, mon a b c d ∈ W := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a c d
    rcases lt_or_ge b 2 with hb | hb
    · by_cases hc : 2 ≤ c
      · rw [mon_c a b c d hc]; exact zero_mem _
      · by_cases hd : 2 ≤ d
        · rw [mon_d a b c d hd]; exact zero_mem _
        · rw [mon_a]
          exact Submodule.subset_span
            ⟨(⟨a % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨b, hb⟩, ⟨c, by omega⟩, ⟨d, by omega⟩), rfl⟩
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
      rw [mon_b2]
      exact sub_mem (ih b' (by omega) a c d) (ih b' (by omega) (a+2) c d)

instance instFD : FiniteDimensional ℂ H := by
  have hW : W = ⊤ := eq_top_iff.2 (by
    rw [← V_top]
    exact Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact mon_W _ _ _ _))
  exact ⟨⟨(Set.finite_range m4).toFinset, by rw [Set.Finite.coe_toFinset]; exact hW⟩⟩

end FD

section QPsec

abbrev FQ := FreeAlgebra ℂ (Fin 2)
abbrev Q : Type := OMA.S_mo_68274.QuantumPlane (-1)

noncomputable def cQ : RingCon FQ :=
  (TwoSidedIdeal.span ({FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2),
    FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2),
    FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
      (-1 : ℂ) • (FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2))} : Set FQ)).ringCon


noncomputable def mkQ : FQ →ₐ[ℂ] Q := RingCon.mkₐ ℂ cQ

noncomputable def xq : Q := mkQ (FreeAlgebra.ι ℂ (0 : Fin 2))
noncomputable def yq : Q := mkQ (FreeAlgebra.ι ℂ (1 : Fin 2))

structure QRels {B : Type*} [Ring B] (X Y : B) : Prop where
  xx : X*X = 0
  yy : Y*Y = 0
  xy : X*Y = -(Y*X)

noncomputable def liftQ {B : Type*} [Ring B] [Algebra ℂ B] (X Y : B) (h : QRels X Y) :
    Q →ₐ[ℂ] B :=
  RingCon.liftₐ cQ (FreeAlgebra.lift ℂ ![X, Y]) (by
    intro a b hab
    have h1 : a - b ∈ TwoSidedIdeal.span ({FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2),
      FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2),
      FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
        (-1 : ℂ) • (FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2))} : Set FQ) :=
      (TwoSidedIdeal.rel_iff _ _ _).1 hab
    have h2 : TwoSidedIdeal.span ({FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2),
      FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2),
      FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
        (-1 : ℂ) • (FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2))} : Set FQ) ≤
        TwoSidedIdeal.ker ((FreeAlgebra.lift ℂ ![X, Y] : FQ →ₐ[ℂ] B) : FQ →+* B) := by
      rw [TwoSidedIdeal.span_le]
      intro r hr
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      rcases hr with rfl | rfl | rfl
      · simpa using h.xx
      · simpa using h.yy
      · simp
        rw [h.xy, neg_add_cancel]
    have h3 := (TwoSidedIdeal.mem_ker _).1 (h2 h1)
    show _ = _
    simpa [sub_eq_zero] using h3)

theorem mkQ_surj : Function.Surjective mkQ := by exact RingCon.mkₐ_surjective cQ

lemma mkQ_rel (r : FQ) (hr : r ∈ ({FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2),
    FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2),
    FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
      (-1 : ℂ) • (FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2))} : Set FQ)) :
    mkQ r = 0 := by
  have : cQ r 0 := (TwoSidedIdeal.rel_iff _ _ _).2 (by simpa using TwoSidedIdeal.subset_span hr)
  exact (RingCon.eq cQ).2 this

lemma xq_xq : xq*xq = 0 := by
  have := mkQ_rel (FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2)) (by simp)
  simpa [xq] using this

lemma yq_yq : yq*yq = 0 := by
  have := mkQ_rel (FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2)) (by simp)
  simpa [yq] using this

lemma xq_yq : xq*yq = -(yq*xq) := by
  have := mkQ_rel (FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
      (-1 : ℂ) • (FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2))) (by simp)
  have h2 : xq*yq + yq*xq = 0 := by simpa [xq, yq] using this
  exact eq_neg_of_add_eq_zero_left h2

theorem qrels : QRels xq yq := ⟨xq_xq, yq_yq, xq_yq⟩

theorem liftQ_mk {B : Type*} [Ring B] [Algebra ℂ B] (X Y : B) (h : QRels X Y) (a : FQ) :
    liftQ X Y h (mkQ a) = FreeAlgebra.lift ℂ ![X, Y] a := rfl

theorem liftQ_xq {B : Type*} [Ring B] [Algebra ℂ B] (X Y : B) (h : QRels X Y) :
    liftQ X Y h xq = X := by
  rw [xq, liftQ_mk]; simp

theorem liftQ_yq {B : Type*} [Ring B] [Algebra ℂ B] (X Y : B) (h : QRels X Y) :
    liftQ X Y h yq = Y := by
  rw [yq, liftQ_mk]; simp

theorem Q_ext {B : Type*} [Semiring B] [Algebra ℂ B] {f f' : Q →ₐ[ℂ] B} (h1 : f xq = f' xq)
    (h2 : f yq = f' yq) : f = f' := by
  have : f.comp mkQ = f'.comp mkQ := by
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i
    · exact h1
    · exact h2
  refine DFunLike.ext _ _ (fun a => ?_)
  obtain ⟨b, rfl⟩ := mkQ_surj a
  exact DFunLike.congr_fun this b

theorem Q_induction {P : Q → Prop} (hx : P xq) (hy : P yq)
    (hc : ∀ r : ℂ, P (algebraMap ℂ Q r)) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) : ∀ a, P a := by
  intro a
  obtain ⟨a, rfl⟩ := mkQ_surj a
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact hc r
  | grade1 i =>
    fin_cases i
    · exact hx
    · exact hy
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

noncomputable def augQ : Q →ₐ[ℂ] ℂ := liftQ 0 0 ⟨by simp, by simp, by simp⟩

@[simp] lemma augQ_x : augQ xq = 0 := liftQ_xq _ _ _
@[simp] lemma augQ_y : augQ yq = 0 := liftQ_yq _ _ _

instance : Nontrivial Q := augQ.toRingHom.domain_nontrivial

lemma yq_xq : yq*xq = -(xq*yq) := by rw [xq_yq, neg_neg]
lemma xq_xq_yq : xq*(xq*yq) = 0 := by rw [← mul_assoc, xq_xq, zero_mul]
lemma yq_xq_yq : yq*(xq*yq) = 0 := by
  rw [← mul_assoc, yq_xq, neg_mul, mul_assoc, yq_yq, mul_zero, neg_zero]
lemma xq_yq_xq : xq*(yq*xq) = 0 := by rw [yq_xq, mul_neg, xq_xq_yq, neg_zero]
lemma xq_yq_y : xq*yq*yq = 0 := by rw [mul_assoc, yq_yq, mul_zero]
lemma xyxy : xq*(yq*(xq*yq)) = 0 := by rw [yq_xq_yq, mul_zero]

lemma xyx' : xq*yq*xq = 0 := by rw [mul_assoc, xq_yq_xq]
lemma xyxy' : xq*yq*(xq*yq) = 0 := by rw [mul_assoc, xyxy]

lemma nn_zero (b c d : ℂ) :
    (b•xq + c•yq + d•(xq*yq)) * (b•xq + c•yq + d•(xq*yq)) = 0 := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, xq_xq, yq_yq, yq_xq,
    xq_xq_yq, yq_xq_yq, xyx', xq_yq_y, xyxy', smul_zero, smul_neg]
  module

lemma nn_mul (b c d b' c' d' : ℂ) :
    (b•xq + c•yq + d•(xq*yq)) * (b'•xq + c'•yq + d'•(xq*yq)) = (b*c' - c*b')•(xq*yq) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, xq_xq, yq_yq, yq_xq,
    xq_xq_yq, yq_xq_yq, xyx', xq_yq_y, xyxy', smul_zero, smul_neg]
  module

lemma exp_mul (a a' : ℂ) (n n' : Q) :
    (a•(1:Q) + n) * (a'•(1:Q) + n') = (a*a')•(1:Q) + (a•n' + a'•n) + n*n' := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one]
  module

lemma Q_decomp : ∀ r : Q, ∃ a b c d : ℂ, r = a•(1:Q) + (b•xq + c•yq + d•(xq*yq)) := by
  apply Q_induction
  · exact ⟨0, 1, 0, 0, by simp⟩
  · exact ⟨0, 0, 1, 0, by simp⟩
  · intro r; exact ⟨r, 0, 0, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
  · rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨a', b', c', d', rfl⟩
    exact ⟨a + a', b + b', c + c', d + d', by module⟩
  · rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨a', b', c', d', rfl⟩
    refine ⟨a*a', a*b' + a'*b, a*c' + a'*c, a*d' + a'*d + (b*c' - c*b'), ?_⟩
    rw [exp_mul, nn_mul]
    module

lemma Q_decomp' (r : Q) : ∃ (a : ℂ) (n : Q), r = a•(1:Q) + n ∧ n*n = 0 ∧ augQ n = 0 := by
  obtain ⟨a, b, c, d, h⟩ := Q_decomp r
  exact ⟨a, _, h, nn_zero b c d, by simp⟩

lemma Q_idem (r : Q) (hr : r * r = r) : r = 0 ∨ r = 1 := by
  obtain ⟨a, n, h0, hnn, haug⟩ := Q_decomp' r
  have hra : augQ r = a := by rw [h0]; simp [haug]
  have h1 : r*r = (a*a)•(1:Q) + (a•n + a•n) := by
    rw [h0, exp_mul, hnn]; simp
  have ha : a*a = a := by
    have := congrArg augQ hr
    rw [map_mul, hra] at this; exact this
  have ha' : a = 0 ∨ a = 1 := by
    have : a*(a-1) = 0 := by rw [mul_sub, mul_one, ha, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  rcases ha' with rfl | rfl
  · left
    rw [← hr, h1]; simp
  · right
    have h4 : r = (1:ℂ)•(1:Q) + (n + n) := by
      rw [← hr, h1]; simp
    have h5 := h4
    rw [h0] at h5
    have h6 := add_left_cancel h5
    have h3 : n = 0 := by simpa using h6
    rw [h0, h3]; simp

end QPsec

section Mat

abbrev A := Matrix (Fin 2) (Fin 2) Q

noncomputable def cm : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] A := (Algebra.ofId ℂ Q).mapMatrix
noncomputable def D (z : Q) : A := Matrix.diagonal (fun _ => z)

def Gc : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
def Xc : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 2, 0]
def γc : Matrix (Fin 2) (Fin 2) ℂ := Gc * Xc

lemma Gc_sq : Gc * Gc = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Gc, Matrix.mul_apply, Fin.sum_univ_two]

lemma Gc4 : Gc^4 = 1 := by
  rw [show Gc^4 = (Gc*Gc)*(Gc*Gc) by noncomm_ring, Gc_sq]; simp

lemma GX : Gc * Xc + Xc * Gc = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Gc, Xc, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring)

lemma XX : Xc * Xc = 1 - Gc * Gc := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Gc, Xc, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

lemma Gγ : Gc * γc + γc * Gc = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [γc, Gc, Xc, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp)

lemma Xγ : Xc * γc + γc * Xc = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [γc, Gc, Xc, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring)

lemma γγ : γc * γc = (2:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [γc, Gc, Xc, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp

lemma D_mul (z z' : Q) : D z * D z' = D (z*z') := by
  simp [D, Matrix.diagonal_mul_diagonal]
lemma D_add (z z' : Q) : D z + D z' = D (z+z') := by
  simp [D, Matrix.diagonal_add]
lemma D_zero : D 0 = 0 := by simp [D]
lemma D_one : D 1 = 1 := by simp [D]

lemma comm_cm_D (M : Matrix (Fin 2) (Fin 2) ℂ) (z : Q) : cm M * D z = D z * cm M := by
  ext i j
  simp [D, cm, Matrix.mul_diagonal, Matrix.diagonal_mul, Algebra.commutes]

noncomputable def Y (z : Q) : A := cm γc * D z

lemma Y_mul (z z' : Q) : Y z * Y z' = cm (γc*γc) * D (z*z') := by
  simp only [Y]
  rw [map_mul, ← D_mul]
  calc cm γc * D z * (cm γc * D z') = cm γc * (D z * cm γc) * D z' := by simp only [mul_assoc]
    _ = cm γc * (cm γc * D z) * D z' := by rw [← comm_cm_D]
    _ = _ := by simp only [mul_assoc]

lemma cmY (M : Matrix (Fin 2) (Fin 2) ℂ) (z : Q) : cm M * Y z = cm (M*γc) * D z := by
  simp [Y, ← mul_assoc, map_mul]

lemma Ycm (M : Matrix (Fin 2) (Fin 2) ℂ) (z : Q) : Y z * cm M = cm (γc*M) * D z := by
  simp only [Y]
  rw [mul_assoc, ← comm_cm_D, ← mul_assoc, ← map_mul]

theorem ARels : Rels (cm Gc) (cm Xc) (Y xq) (Y yq) where
  g4 := by rw [← map_pow, Gc4, map_one]
  gx := by rw [← map_mul, ← map_mul, ← map_add, GX, map_zero]
  gy1 := by rw [cmY, Ycm, ← add_mul, ← map_add, Gγ, map_zero, zero_mul]
  gy2 := by rw [cmY, Ycm, ← add_mul, ← map_add, Gγ, map_zero, zero_mul]
  xx := by rw [← map_mul, XX, map_sub, map_one, map_mul]
  y1y1 := by rw [Y_mul, xq_xq, D_zero, mul_zero]
  y2y2 := by rw [Y_mul, yq_yq, D_zero, mul_zero]
  xy1 := by rw [cmY, Ycm, ← add_mul, ← map_add, Xγ, map_zero, zero_mul]
  xy2 := by rw [cmY, Ycm, ← add_mul, ← map_add, Xγ, map_zero, zero_mul]
  y1y2 := by
    rw [Y_mul, Y_mul, ← mul_add, D_add, xq_yq, neg_add_cancel, D_zero, mul_zero]

noncomputable def Phi0 : H →ₐ[ℂ] A := liftH (cm Gc) (cm Xc) (Y xq) (Y yq) ARels

lemma Phi0_g : Phi0 g = cm Gc := liftH_g _ _ _ _ _
lemma Phi0_x : Phi0 x = cm Xc := liftH_x _ _ _ _ _
lemma Phi0_y1 : Phi0 y1 = Y xq := liftH_y1 _ _ _ _ _
lemma Phi0_y2 : Phi0 y2 = Y yq := liftH_y2 _ _ _ _ _

end Mat

section BlockSec

noncomputable def e : H := (1/2:ℂ) • (1 - g*g)

noncomputable def cB : RingCon H := (TwoSidedIdeal.span ({1 - e} : Set H)).ringCon

abbrev BlockH : Type := OMA.S_mo_68274.Block e


noncomputable def piB : H →ₐ[ℂ] BlockH := RingCon.mkₐ ℂ cB

theorem piB_surj : Function.Surjective piB := by exact RingCon.mkₐ_surjective cB

lemma piB_one_sub : piB (1 - e) = 0 := by
  have : cB (1 - e) 0 := (TwoSidedIdeal.rel_iff _ _ _).2
    (by simpa using TwoSidedIdeal.subset_span (Set.mem_singleton (1 - e)))
  exact (RingCon.eq cB).2 this

noncomputable def liftB {B' : Type*} [Ring B'] [Algebra ℂ B'] (f : H →ₐ[ℂ] B') (hf : f (1 - e) = 0) :
    BlockH →ₐ[ℂ] B' :=
  RingCon.liftₐ cB f (by
    intro a b hab
    have h1 : a - b ∈ TwoSidedIdeal.span ({1 - e} : Set H) := (TwoSidedIdeal.rel_iff _ _ _).1 hab
    have h2 : TwoSidedIdeal.span ({1 - e} : Set H) ≤ TwoSidedIdeal.ker (f : H →+* B') := by
      rw [TwoSidedIdeal.span_le]
      intro r hr
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      rw [Set.mem_singleton_iff] at hr
      subst hr
      simpa using hf
    have h3 := (TwoSidedIdeal.mem_ker _).1 (h2 h1)
    show _ = _
    simpa [sub_eq_zero] using h3)

lemma liftB_pi {B' : Type*} [Ring B'] [Algebra ℂ B'] (f : H →ₐ[ℂ] B') (hf : f (1 - e) = 0) (a : H) :
    liftB f hf (piB a) = f a := rfl

theorem B_ext {B' : Type*} [Semiring B'] [Algebra ℂ B'] {f f' : BlockH →ₐ[ℂ] B'}
    (h : f.comp piB = f'.comp piB) : f = f' := by
  refine DFunLike.ext _ _ (fun a => ?_)
  obtain ⟨b, rfl⟩ := piB_surj a
  exact DFunLike.congr_fun h b

lemma e_idem : e * e = e := by
  unfold e
  simp only [smul_mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul]
  have : g*g*(g*g) = 1 := gggg
  rw [this]; module

lemma gg_y1 : g*g*y1 = y1*(g*g) := by
  rw [mul_assoc, hgy1, mul_neg, gu_assoc y1 hgy1, neg_neg]
lemma gg_y2 : g*g*y2 = y2*(g*g) := by
  rw [mul_assoc, hgy2, mul_neg, gu_assoc y2 hgy2, neg_neg]

lemma e_central : ∀ a : H, e * a = a * e := by
  have key : ∀ a : H, (g*g) * a = a * (g*g) := by
    apply H_induction
    · exact mul_assoc g g g
    · exact gg_x
    · exact gg_y1
    · exact gg_y2
    · intro r; exact (Algebra.commutes r _).symm
    · intro a b ha hb; rw [mul_add, add_mul, ha, hb]
    · intro a b ha hb; rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  intro a
  unfold e
  rw [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul, key]

structure Dat {B : Type*} [Ring B] [Algebra ℂ B] (G X Y1 Y2 : B) : Prop where
  rels : Rels G X Y1 Y2
  gg : G*G = -1

theorem Rels.map {B B' : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B'] (f : B →ₐ[ℂ] B')
    {G X Y1 Y2 : B} (h : Rels G X Y1 Y2) : Rels (f G) (f X) (f Y1) (f Y2) where
  g4 := by rw [← map_pow, h.g4, map_one]
  gx := by rw [← map_mul, ← map_mul, ← map_add, h.gx, map_zero]
  gy1 := by rw [← map_mul, ← map_mul, ← map_add, h.gy1, map_zero]
  gy2 := by rw [← map_mul, ← map_mul, ← map_add, h.gy2, map_zero]
  xx := by rw [← map_mul, h.xx, map_sub, map_one, map_mul]
  y1y1 := by rw [← map_mul, h.y1y1, map_zero]
  y2y2 := by rw [← map_mul, h.y2y2, map_zero]
  xy1 := by rw [← map_mul, ← map_mul, ← map_add, h.xy1, map_zero]
  xy2 := by rw [← map_mul, ← map_mul, ← map_add, h.xy2, map_zero]
  y1y2 := by rw [← map_mul, ← map_mul, ← map_add, h.y1y2, map_zero]

lemma piB_e : piB e = 1 := by
  have h := piB_one_sub
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h.symm

lemma piB_gg : piB g * piB g = -1 := by
  have h : piB ((1/2:ℂ) • (1 - g*g)) = 1 := piB_e
  rw [map_smul, map_sub, map_one, map_mul] at h
  calc piB g * piB g = 1 - (2:ℂ) • ((1/2:ℂ) • (1 - piB g * piB g)) := by module
    _ = -1 := by rw [h]; module

theorem datB : Dat (piB g) (piB x) (piB y1) (piB y2) := ⟨relsH.map piB, piB_gg⟩

end BlockSec

section Units

variable {B : Type*} [Ring B] [Algebra ℂ B] {G X Y1 Y2 : B}

noncomputable def uu (G : B) : B := Complex.I • G
noncomputable def p0 (G : B) : B := (1/2:ℂ) • (1 - uu G)
noncomputable def p1 (G : B) : B := (1/2:ℂ) • (1 + uu G)

lemma uu_sq (d : Dat G X Y1 Y2) : uu G * uu G = 1 := by
  unfold uu; rw [smul_mul_smul_comm, d.gg]; simp

lemma XG (d : Dat G X Y1 Y2) : X*G = -(G*X) := eq_neg_of_add_eq_zero_right d.rels.gx

lemma Xu (d : Dat G X Y1 Y2) : X * uu G = -(uu G * X) := by
  unfold uu; rw [mul_smul_comm, smul_mul_assoc, XG d, smul_neg]

lemma XX2 (d : Dat G X Y1 Y2) : X*X = (2:ℂ)•(1:B) := by
  rw [d.rels.xx, d.gg]; module

lemma p0p0 (d : Dat G X Y1 Y2) : p0 G * p0 G = p0 G := by
  unfold p0; rw [smul_mul_smul_comm]; simp only [mul_sub, sub_mul, mul_one, one_mul, uu_sq d]
  module

lemma p1p1 (d : Dat G X Y1 Y2) : p1 G * p1 G = p1 G := by
  unfold p1; rw [smul_mul_smul_comm]; simp only [mul_add, add_mul, mul_one, one_mul, uu_sq d]
  module

lemma p0p1 (d : Dat G X Y1 Y2) : p0 G * p1 G = 0 := by
  unfold p0 p1; rw [smul_mul_smul_comm]; simp only [mul_add, mul_sub, sub_mul, add_mul, mul_one, one_mul, uu_sq d]
  module

lemma p1p0 (d : Dat G X Y1 Y2) : p1 G * p0 G = 0 := by
  unfold p0 p1; rw [smul_mul_smul_comm]; simp only [mul_add, mul_sub, sub_mul, add_mul, mul_one, one_mul, uu_sq d]
  module

lemma Xp0 (d : Dat G X Y1 Y2) : X * p0 G = p1 G * X := by
  unfold p0 p1
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul,
    Xu d]
  module

lemma Xp1 (d : Dat G X Y1 Y2) : X * p1 G = p0 G * X := by
  unfold p0 p1
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul,
    Xu d]
  module

lemma A1 (d : Dat G X Y1 Y2) (r : B) : p0 G * (p0 G * r) = p0 G * r := by rw [← mul_assoc, p0p0 d]
lemma A2 (d : Dat G X Y1 Y2) (r : B) : p1 G * (p1 G * r) = p1 G * r := by rw [← mul_assoc, p1p1 d]
lemma A3 (d : Dat G X Y1 Y2) (r : B) : p0 G * (p1 G * r) = 0 := by
  rw [← mul_assoc, p0p1 d, zero_mul]
lemma A4 (d : Dat G X Y1 Y2) (r : B) : p1 G * (p0 G * r) = 0 := by
  rw [← mul_assoc, p1p0 d, zero_mul]
lemma A5 (d : Dat G X Y1 Y2) (r : B) : X * (p0 G * r) = p1 G * (X * r) := by
  rw [← mul_assoc, Xp0 d, mul_assoc]
lemma A6 (d : Dat G X Y1 Y2) (r : B) : X * (p1 G * r) = p0 G * (X * r) := by
  rw [← mul_assoc, Xp1 d, mul_assoc]
lemma A7 (d : Dat G X Y1 Y2) (r : B) : X * (X * r) = (2:ℂ) • r := by
  rw [← mul_assoc, XX2 d, smul_mul_assoc, one_mul]

noncomputable def EE (G X : B) : Fin 2 → Fin 2 → B :=
  ![![p0 G, p0 G * X], ![(1/2:ℂ) • (p1 G * X), p1 G]]

lemma hE (d : Dat G X Y1 Y2) (i j k l : Fin 2) :
    EE G X i j * EE G X k l = if j = k then EE G X i l else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [EE, mul_assoc, mul_smul_comm, smul_mul_assoc, p0p0 d, p1p1 d, p0p1 d, p1p0 d, Xp0 d,
      Xp1 d, XX2 d, A1 d, A2 d, A3 d, A4 d, A5 d, A6 d, A7 d, smul_smul]

lemma E_sum (_d : Dat G X Y1 Y2) : EE G X 0 0 + EE G X 1 1 = 1 := by
  simp only [EE]; simp [p0, p1]; module

-- the elements w and z
lemma hG1 (d : Dat G X Y1 Y2) : G*(G*X) = -X := by rw [← mul_assoc, d.gg]; simp
lemma hG2 (d : Dat G X Y1 Y2) : (G*X)*G = X := by
  rw [mul_assoc, XG d, mul_neg, ← mul_assoc, d.gg]; simp

lemma ww_G (d : Dat G X Y1 Y2) : G*(G*X) = -((G*X)*G) := by rw [hG1 d, hG2 d]
lemma ww_X (d : Dat G X Y1 Y2) : X*(G*X) = -((G*X)*X) := by rw [← mul_assoc, XG d, neg_mul]
lemma ww_ww (d : Dat G X Y1 Y2) : (G*X)*(G*X) = (2:ℂ)•(1:B) := by
  rw [mul_assoc, ww_X d, mul_neg, ← mul_assoc, hG1 d, neg_mul, neg_neg, XX2 d]

lemma ww_Y (Y : B) (hyG : G*Y = -(Y*G)) (hyX : X*Y = -(Y*X)) : Y*(G*X) = (G*X)*Y := by
  have hYG : Y*G = -(G*Y) := by rw [hyG, neg_neg]
  have hYX : Y*X = -(X*Y) := by rw [hyX, neg_neg]
  calc Y*(G*X) = (Y*G)*X := (mul_assoc _ _ _).symm
    _ = -(G*Y)*X := by rw [hYG]
    _ = -(G*(Y*X)) := by rw [neg_mul, mul_assoc]
    _ = -(G*(-(X*Y))) := by rw [hYX]
    _ = G*(X*Y) := by rw [mul_neg, neg_neg]
    _ = (G*X)*Y := (mul_assoc _ _ _).symm

noncomputable def zz (G X Y : B) : B := (1/2:ℂ) • ((G*X)*Y)

lemma zz_mul (d : Dat G X Y1 Y2) (Ya Yb : B) (hA : Ya*(G*X) = (G*X)*Ya) :
    zz G X Ya * zz G X Yb = (1/2:ℂ) • (Ya*Yb) := by
  unfold zz
  rw [smul_mul_smul_comm]
  have : ((G*X)*Ya)*((G*X)*Yb) = (2:ℂ)•(Ya*Yb) := by
    calc ((G*X)*Ya)*((G*X)*Yb) = (G*X)*((Ya*(G*X))*Yb) := by simp only [mul_assoc]
      _ = (G*X)*(((G*X)*Ya)*Yb) := by rw [hA]
      _ = ((G*X)*(G*X))*(Ya*Yb) := by simp only [mul_assoc]
      _ = (2:ℂ)•(Ya*Yb) := by rw [ww_ww d, smul_mul_assoc, one_mul]
  rw [this, smul_smul]; norm_num

lemma zz_G (d : Dat G X Y1 Y2) (Y : B) (hyG : G*Y = -(Y*G)) : zz G X Y * G = G * zz G X Y := by
  have hYG : Y*G = -(G*Y) := by rw [hyG, neg_neg]
  unfold zz
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  calc ((G*X)*Y)*G = (G*X)*(Y*G) := mul_assoc _ _ _
    _ = (G*X)*(-(G*Y)) := by rw [hYG]
    _ = -(((G*X)*G)*Y) := by rw [mul_neg, ← mul_assoc]
    _ = (G*(G*X))*Y := by rw [ww_G d, neg_mul]
    _ = G*((G*X)*Y) := mul_assoc _ _ _

lemma zz_X (d : Dat G X Y1 Y2) (Y : B) (hyX : X*Y = -(Y*X)) : zz G X Y * X = X * zz G X Y := by
  have hYX : Y*X = -(X*Y) := by rw [hyX, neg_neg]
  unfold zz
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  calc ((G*X)*Y)*X = (G*X)*(Y*X) := mul_assoc _ _ _
    _ = (G*X)*(-(X*Y)) := by rw [hYX]
    _ = -(((G*X)*X)*Y) := by rw [mul_neg, ← mul_assoc]
    _ = (X*(G*X))*Y := by rw [ww_X d, neg_mul]
    _ = X*((G*X)*Y) := mul_assoc _ _ _

end Units

section MatHom

noncomputable def matHomL {B : Type*} [Ring B] [Algebra ℂ B] (E : Fin 2 → Fin 2 → B)
    (ψ : Q →ₐ[ℂ] B) : A →ₗ[ℂ] B where
  toFun M := ∑ i, ∑ j, E i j * ψ (M i j)
  map_add' M N := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c M := by simp [Finset.smul_sum, mul_smul_comm]

lemma matHomL_single {B : Type*} [Ring B] [Algebra ℂ B] (E : Fin 2 → Fin 2 → B)
    (ψ : Q →ₐ[ℂ] B) (i j : Fin 2) (a : Q) :
    matHomL E ψ (Matrix.single i j a) = E i j * ψ a := by
  fin_cases i <;> fin_cases j <;> simp [matHomL, Matrix.single_apply, Fin.sum_univ_two]

lemma matHomL_mul {B : Type*} [Ring B] [Algebra ℂ B] (E : Fin 2 → Fin 2 → B)
    (ψ : Q →ₐ[ℂ] B) (hE : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hc : ∀ i j a, E i j * ψ a = ψ a * E i j) (M N : A) :
    matHomL E ψ (M * N) = matHomL E ψ M * matHomL E ψ N := by
  refine Matrix.induction_on' M ?_ ?_ ?_
  · simp
  · intro p q hp hq
    rw [add_mul, map_add, map_add, add_mul, hp, hq]
  · intro i j x
    refine Matrix.induction_on' N ?_ ?_ ?_
    · simp
    · intro p q hp hq
      rw [mul_add, map_add, map_add, mul_add, hp, hq]
    · intro k l y
      by_cases hjk : j = k
      · subst hjk
        rw [Matrix.single_mul_single_same, matHomL_single, matHomL_single, matHomL_single]
        have : E i j * ψ x * (E j l * ψ y) = (E i j * E j l) * (ψ x * ψ y) := by
          calc E i j * ψ x * (E j l * ψ y) = E i j * (ψ x * E j l) * ψ y := by simp only [mul_assoc]
            _ = E i j * (E j l * ψ x) * ψ y := by rw [← hc]
            _ = (E i j * E j l) * (ψ x * ψ y) := by simp only [mul_assoc]
        rw [this, hE]; simp
      · rw [Matrix.single_mul_single_of_ne (h := hjk), map_zero, matHomL_single, matHomL_single]
        have : E i j * ψ x * (E k l * ψ y) = (E i j * E k l) * (ψ x * ψ y) := by
          calc E i j * ψ x * (E k l * ψ y) = E i j * (ψ x * E k l) * ψ y := by simp only [mul_assoc]
            _ = E i j * (E k l * ψ x) * ψ y := by rw [← hc]
            _ = (E i j * E k l) * (ψ x * ψ y) := by simp only [mul_assoc]
        rw [this, hE, if_neg hjk]; simp

noncomputable def matHom {B : Type*} [Ring B] [Algebra ℂ B] (E : Fin 2 → Fin 2 → B)
    (ψ : Q →ₐ[ℂ] B) (hE : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (h1 : E 0 0 + E 1 1 = 1) (hc : ∀ i j a, E i j * ψ a = ψ a * E i j) : A →ₐ[ℂ] B :=
  AlgHom.ofLinearMap (matHomL E ψ)
    (by simp [matHomL, Matrix.one_apply, Fin.sum_univ_two, h1])
    (matHomL_mul E ψ hE hc)

lemma matHom_single {B : Type*} [Ring B] [Algebra ℂ B] (E : Fin 2 → Fin 2 → B)
    (ψ : Q →ₐ[ℂ] B) (hE : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (h1 : E 0 0 + E 1 1 = 1) (hc : ∀ i j a, E i j * ψ a = ψ a * E i j) (i j : Fin 2) (a : Q) :
    matHom E ψ hE h1 hc (Matrix.single i j a) = E i j * ψ a := matHomL_single E ψ i j a

lemma matHom_apply {B : Type*} [Ring B] [Algebra ℂ B] (E : Fin 2 → Fin 2 → B)
    (ψ : Q →ₐ[ℂ] B) (hE : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (h1 : E 0 0 + E 1 1 = 1) (hc : ∀ i j a, E i j * ψ a = ψ a * E i j) (M : A) :
    matHom E ψ hE h1 hc M = ∑ i, ∑ j, E i j * ψ (M i j) := rfl

theorem A_ext {B : Type*} [Semiring B] [Algebra ℂ B] {f f' : A →ₐ[ℂ] B}
    (h : ∀ i j a, f (Matrix.single i j a) = f' (Matrix.single i j a)) : f = f' := by
  refine DFunLike.ext _ _ (fun M => ?_)
  refine Matrix.induction_on' M ?_ ?_ ?_
  · simp
  · intro p q hp hq; rw [map_add, map_add, hp, hq]
  · exact h

end MatHom

section Assembly

lemma mul_algebraMap_eq_smul {B : Type*} [Ring B] [Algebra ℂ B] (E : B) (c : ℂ) :
    E * algebraMap ℂ B c = c • E := by
  rw [← Algebra.commutes, ← Algebra.smul_def]

lemma comm_p0 {B : Type*} [Ring B] [Algebra ℂ B] {G c : B} (hG : c*G = G*c) :
    p0 G * c = c * p0 G := by
  unfold p0 uu
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul, hG]

lemma comm_p1 {B : Type*} [Ring B] [Algebra ℂ B] {G c : B} (hG : c*G = G*c) :
    p1 G * c = c * p1 G := by
  unfold p1 uu
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, hG]

lemma comm_E {B : Type*} [Ring B] [Algebra ℂ B] {G X c : B} (hG : c*G = G*c) (hX : c*X = X*c)
    (i j : Fin 2) : EE G X i j * c = c * EE G X i j := by
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact comm_p0 hG
  · show p0 G * X * c = c * (p0 G * X)
    rw [mul_assoc, ← hX, ← mul_assoc, comm_p0 hG, mul_assoc]
  · show (1/2:ℂ) • (p1 G * X) * c = c * ((1/2:ℂ) • (p1 G * X))
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [mul_assoc, ← hX, ← mul_assoc, comm_p1 hG, mul_assoc]
  · exact comm_p1 hG

lemma hY1G : piB g * piB y1 = -(piB y1 * piB g) := eq_neg_of_add_eq_zero_left datB.rels.gy1
lemma hY1X : piB x * piB y1 = -(piB y1 * piB x) := eq_neg_of_add_eq_zero_left datB.rels.xy1
lemma hY2G : piB g * piB y2 = -(piB y2 * piB g) := eq_neg_of_add_eq_zero_left datB.rels.gy2
lemma hY2X : piB x * piB y2 = -(piB y2 * piB x) := eq_neg_of_add_eq_zero_left datB.rels.xy2
lemma hY12 : piB y1 * piB y2 = -(piB y2 * piB y1) := eq_neg_of_add_eq_zero_left datB.rels.y1y2
lemma hA1 : piB y1 * (piB g * piB x) = (piB g * piB x) * piB y1 := ww_Y _ hY1G hY1X
lemma hA2 : piB y2 * (piB g * piB x) = (piB g * piB x) * piB y2 := ww_Y _ hY2G hY2X

noncomputable abbrev z1 : BlockH := zz (piB g) (piB x) (piB y1)
noncomputable abbrev z2 : BlockH := zz (piB g) (piB x) (piB y2)

theorem qrB : QRels z1 z2 where
  xx := by rw [zz_mul datB _ _ hA1, datB.rels.y1y1, smul_zero]
  yy := by rw [zz_mul datB _ _ hA2, datB.rels.y2y2, smul_zero]
  xy := by rw [zz_mul datB _ _ hA1, zz_mul datB _ _ hA2, hY12, smul_neg]

noncomputable def psiB : Q →ₐ[ℂ] BlockH := liftQ z1 z2 qrB

lemma psi_comm : ∀ a : Q, psiB a * piB g = piB g * psiB a ∧ psiB a * piB x = piB x * psiB a := by
  apply Q_induction
  · rw [psiB, liftQ_xq]; exact ⟨zz_G datB _ hY1G, zz_X datB _ hY1X⟩
  · rw [psiB, liftQ_yq]; exact ⟨zz_G datB _ hY2G, zz_X datB _ hY2X⟩
  · intro r
    rw [AlgHom.commutes]
    exact ⟨Algebra.commutes r _, Algebra.commutes r _⟩
  · rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [map_add]
    exact ⟨by rw [add_mul, mul_add, h1, h3], by rw [add_mul, mul_add, h2, h4]⟩
  · rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [map_mul]
    exact ⟨by rw [mul_assoc, h3, ← mul_assoc, h1, mul_assoc], by rw [mul_assoc, h4, ← mul_assoc, h2, mul_assoc]⟩

noncomputable abbrev EEb : Fin 2 → Fin 2 → BlockH := EE (piB g) (piB x)

lemma hEb (i j k l : Fin 2) : EEb i j * EEb k l = if j = k then EEb i l else 0 := hE datB i j k l
lemma Esum : EEb 0 0 + EEb 1 1 = 1 := E_sum datB
lemma hcb (i j : Fin 2) (a : Q) : EEb i j * psiB a = psiB a * EEb i j :=
  comm_E (psi_comm a).1 (psi_comm a).2 i j

noncomputable def Psi : A →ₐ[ℂ] BlockH := matHom EEb psiB hEb Esum hcb

lemma Psi_single (i j : Fin 2) (a : Q) : Psi (Matrix.single i j a) = EEb i j * psiB a :=
  matHom_single EEb psiB hEb Esum hcb i j a

lemma Psi_cm (M : Matrix (Fin 2) (Fin 2) ℂ) : Psi (cm M) = ∑ i, ∑ j, M i j • EEb i j := by
  rw [Psi, matHom_apply]
  simp [cm, mul_algebraMap_eq_smul]

lemma Psi_D (z : Q) : Psi (D z) = psiB z := by
  have : Psi (D z) = (EEb 0 0 + EEb 1 1) * psiB z := by
    rw [Psi, matHom_apply]
    simp [D, Matrix.diagonal_apply, Fin.sum_univ_two, add_mul]
  rw [this, Esum, one_mul]

lemma Psi_Gc : Psi (cm Gc) = piB g := by
  rw [Psi_cm]
  simp only [Fin.sum_univ_two]
  have h1 : EEb 0 0 = p0 (piB g) := rfl
  have h2 : EEb 1 1 = p1 (piB g) := rfl
  have key : Complex.I • p0 (piB g) + (-Complex.I) • p1 (piB g) = piB g := by
    calc Complex.I • p0 (piB g) + (-Complex.I) • p1 (piB g)
        = Complex.I • (p0 (piB g) - p1 (piB g)) := by module
      _ = Complex.I • (-(uu (piB g))) := by unfold p0 p1; congr 1; module
      _ = piB g := by
          rw [smul_neg]; unfold uu; rw [smul_smul, Complex.I_mul_I]; simp
  simpa [Gc, h1, h2] using key

lemma Psi_Xc : Psi (cm Xc) = piB x := by
  rw [Psi_cm]
  simp only [Fin.sum_univ_two]
  have h1 : EEb 0 1 = p0 (piB g) * piB x := rfl
  have h2 : EEb 1 0 = (1/2:ℂ) • (p1 (piB g) * piB x) := rfl
  have h3 : p0 (piB g) + p1 (piB g) = 1 := Esum
  have key : p0 (piB g) * piB x + (2:ℂ) • ((1/2:ℂ) • (p1 (piB g) * piB x)) = piB x := by
    calc p0 (piB g) * piB x + (2:ℂ) • ((1/2:ℂ) • (p1 (piB g) * piB x))
        = (p0 (piB g) + p1 (piB g)) * piB x := by rw [add_mul, smul_smul]; norm_num
      _ = piB x := by rw [h3, one_mul]
  simpa [Xc, h1, h2] using key

lemma wz {B : Type*} [Ring B] [Algebra ℂ B] {G X Y1 Y2 : B} (d : Dat G X Y1 Y2) (Y : B) : (G*X) * zz G X Y = Y := by
  unfold zz; rw [mul_smul_comm, ← mul_assoc, ww_ww d, smul_mul_assoc, one_mul, smul_smul]; simp

lemma Psi_Y (z : Q) : Psi (Y z) = (piB g * piB x) * psiB z := by
  unfold Y γc
  rw [map_mul, map_mul, map_mul, Psi_Gc, Psi_Xc, Psi_D]

end Assembly

section Assembly2

lemma Phi0_e : Phi0 e = 1 := by
  unfold e
  rw [map_smul, map_sub, map_one, map_mul, Phi0_g, ← map_mul, Gc_sq, map_neg, map_one]
  module

lemma Phi0_one_sub : Phi0 (1 - e) = 0 := by rw [map_sub, map_one, Phi0_e, sub_self]

noncomputable def Phi : BlockH →ₐ[ℂ] A := liftB Phi0 Phi0_one_sub

lemma Phi_pi (a : H) : Phi (piB a) = Phi0 a := rfl

lemma cm_single (i j : Fin 2) : cm (Matrix.single i j (1:ℂ)) = Matrix.single i j (1:Q) := by
  ext a b
  simp [cm, Matrix.single_apply]

noncomputable def p0c : Matrix (Fin 2) (Fin 2) ℂ := (1/2:ℂ) • (1 - Complex.I • Gc)
noncomputable def p1c : Matrix (Fin 2) (Fin 2) ℂ := (1/2:ℂ) • (1 + Complex.I • Gc)

lemma p0c_eq : p0c = Matrix.single 0 0 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [p0c, Gc, Matrix.single_apply] <;> norm_num

lemma p1c_eq : p1c = Matrix.single 1 1 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [p1c, Gc, Matrix.single_apply] <;> norm_num

lemma p01c_eq : p0c * Xc = Matrix.single 0 1 1 := by
  rw [p0c_eq]; ext a b; fin_cases a <;> fin_cases b <;>
    simp [Xc, Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_two]

lemma p10c_eq : (1/2:ℂ) • (p1c * Xc) = Matrix.single 1 0 1 := by
  rw [p1c_eq]; ext a b; fin_cases a <;> fin_cases b <;>
    simp [Xc, Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma Phi_g : Phi (piB g) = cm Gc := Phi0_g
lemma Phi_x : Phi (piB x) = cm Xc := Phi0_x
lemma Phi_y1 : Phi (piB y1) = Y xq := Phi0_y1
lemma Phi_y2 : Phi (piB y2) = Y yq := Phi0_y2

lemma Phi_p0 : Phi (p0 (piB g)) = cm p0c := by
  unfold p0 uu p0c
  rw [map_smul, map_sub, map_one, map_smul, Phi_g, map_smul, map_sub, map_one, map_smul]

lemma Phi_p1 : Phi (p1 (piB g)) = cm p1c := by
  unfold p1 uu p1c
  rw [map_smul, map_add, map_one, map_smul, Phi_g, map_smul, map_add, map_one, map_smul]

lemma Phi_EE (i j : Fin 2) : Phi (EEb i j) = Matrix.single i j 1 := by
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show Phi (p0 (piB g)) = _
    rw [Phi_p0, p0c_eq, cm_single]
  · show Phi (p0 (piB g) * piB x) = _
    rw [map_mul, Phi_p0, Phi_x, ← map_mul, p01c_eq, cm_single]
  · show Phi ((1/2:ℂ) • (p1 (piB g) * piB x)) = _
    rw [map_smul, map_mul, Phi_p1, Phi_x, ← map_mul, ← map_smul, p10c_eq, cm_single]
  · show Phi (p1 (piB g)) = _
    rw [Phi_p1, p1c_eq, cm_single]

lemma Phi_psi : ∀ a : Q, Phi (psiB a) = D a := by
  have hz : ∀ (Yb : BlockH) (z : Q), Phi Yb = Y z → Phi (zz (piB g) (piB x) Yb) = D z := by
    intro Yb z h
    unfold zz
    rw [map_smul, map_mul, map_mul, Phi_g, Phi_x, h]
    unfold Y
    have e1 : cm Gc * cm Xc = cm γc := by rw [γc, map_mul]
    rw [e1, ← mul_assoc, ← map_mul, γγ, map_smul, map_one]
    rw [smul_mul_assoc, one_mul, smul_smul]; norm_num
  apply Q_induction
  · rw [psiB, liftQ_xq]; exact hz _ _ Phi_y1
  · rw [psiB, liftQ_yq]; exact hz _ _ Phi_y2
  · intro r
    rw [AlgHom.commutes]
    simp [D, Matrix.algebraMap_eq_diagonal]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, D_add]
  · intro a b ha hb
    rw [map_mul, map_mul, ha, hb, D_mul]

lemma single_mul_D (i j : Fin 2) (a : Q) : Matrix.single i j (1:Q) * D a = Matrix.single i j a := by
  ext p q
  simp [D, Matrix.single_apply, Matrix.mul_apply, Matrix.diagonal_apply]

lemma comp_A : Phi.comp Psi = AlgHom.id ℂ A := by
  apply A_ext
  intro i j a
  show Phi (Psi _) = _
  rw [Psi_single, map_mul, Phi_EE, Phi_psi, single_mul_D]
  rfl

lemma comp_B : Psi.comp Phi = AlgHom.id ℂ BlockH := by
  apply B_ext
  apply H_ext
  · show Psi (Phi (piB g)) = piB g
    rw [Phi_g, Psi_Gc]
  · show Psi (Phi (piB x)) = piB x
    rw [Phi_x, Psi_Xc]
  · show Psi (Phi (piB y1)) = piB y1
    rw [Phi_y1, Psi_Y, psiB, liftQ_xq]; exact wz datB _
  · show Psi (Phi (piB y2)) = piB y2
    rw [Phi_y2, Psi_Y, psiB, liftQ_yq]; exact wz datB _

noncomputable def Theta : A ≃ₐ[ℂ] BlockH := AlgEquiv.ofAlgHom Psi Phi comp_B comp_A

noncomputable def morita : MoritaEquivalence ℂ Q BlockH :=
  MoritaEquivalence.trans ℂ (moritaEquivalenceMatrix Q ℂ (0 : Fin 2))
    (MoritaEquivalence.ofAlgEquiv Theta)

end Assembly2

section Prim

lemma e_ne_zero : e ≠ 0 := by
  intro h
  have := Phi0_e
  rw [h, map_zero] at this
  exact zero_ne_one this

noncomputable def cE : RingCon H where
  r a b := a * e = b * e
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  mul' := fun {a b c d} hab hcd => by
    have hab' : a * e = b * e := hab
    have hcd' : c * e = d * e := hcd
    show a * c * e = b * d * e
    calc a * c * e = a * (c * e) := mul_assoc _ _ _
      _ = a * (d * e) := by rw [hcd']
      _ = a * (e * d) := by rw [e_central d]
      _ = (a * e) * d := (mul_assoc _ _ _).symm
      _ = (b * e) * d := by rw [hab']
      _ = b * (e * d) := mul_assoc _ _ _
      _ = b * (d * e) := by rw [e_central d]
      _ = b * d * e := (mul_assoc _ _ _).symm
  add' := fun {a b c d} hab hcd => by
    have hab' : a * e = b * e := hab
    have hcd' : c * e = d * e := hcd
    show (a + c) * e = (b + d) * e
    rw [add_mul, add_mul, hab', hcd']

lemma pi_inj {a b : H} (h : piB a = piB b) : a * e = b * e := by
  have h1 : cB a b := (RingCon.eq cB).1 h
  have h2 : a - b ∈ TwoSidedIdeal.span ({1 - e} : Set H) := (TwoSidedIdeal.rel_iff _ _ _).1 h1
  have h3 : TwoSidedIdeal.span ({1 - e} : Set H) ≤ TwoSidedIdeal.ofRingCon cE := by
    rw [TwoSidedIdeal.span_le]
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    show (1 - e) * e = 0 * e
    rw [sub_mul, one_mul, e_idem, sub_self, zero_mul]
  have h4 : (a - b) * e = 0 * e := h3 h2
  rw [sub_mul, zero_mul, sub_eq_zero] at h4
  exact h4

lemma Phi0_surj : Function.Surjective Phi0 := by
  intro M
  obtain ⟨h, hh⟩ := piB_surj (Psi M)
  refine ⟨h, ?_⟩
  have := DFunLike.congr_fun comp_A M
  calc Phi0 h = Phi (piB h) := rfl
    _ = Phi (Psi M) := by rw [hh]
    _ = M := this

lemma piB_eq (a : H) : piB a = Psi (Phi0 a) := (DFunLike.congr_fun comp_B (piB a)).symm

lemma e_prim : ∀ f : H, OMA.S_mo_68274.IsCentralIdempotent f → f * e = f → f = 0 ∨ f = e := by
  rintro f ⟨hff, hfc⟩ hfe
  have hcent : ∀ M : A, Phi0 f * M = M * Phi0 f := by
    intro M
    obtain ⟨h, rfl⟩ := Phi0_surj M
    rw [← map_mul, ← map_mul, hfc]
  have hmem : Phi0 f ∈ Set.range (Matrix.scalar (Fin 2) : Q →+* A) :=
    Matrix.mem_range_scalar_of_commute_single (fun i j _ => (hcent _).symm)
  obtain ⟨r, hr⟩ := hmem
  have hsq : Phi0 f * Phi0 f = Phi0 f := by rw [← map_mul, hff]
  have hrr : r * r = r := by
    rw [← hr] at hsq
    have := congrFun (congrFun hsq 0) 0
    simpa [Matrix.scalar_apply, Matrix.diagonal_apply] using this
  rcases Q_idem r hrr with h0 | h1
  · left
    have h : Phi0 f = 0 := by rw [← hr, h0]; simp
    have := pi_inj (a := f) (b := 0) (by rw [piB_eq, h, map_zero, map_zero])
    rw [zero_mul, hfe] at this
    exact this
  · right
    have h : Phi0 f = 1 := by rw [← hr, h1]; simp
    have := pi_inj (a := f) (b := e) (by rw [piB_eq, h, map_one, piB_e])
    rw [e_idem, hfe] at this
    exact this

end Prim

theorem main_proof : ∃ q : ℂ, q ≠ 1 ∧ (∃ n : ℕ, 0 < n ∧ q ^ n = 1) ∧
      ∃ (H : Type) (_ : Ring H) (_ : Algebra ℂ H),
        FiniteDimensional ℂ H ∧ Nonempty (HopfAlgebra ℂ H) ∧
        ∃ e : H, OMA.S_mo_68274.IsPrimitiveCentralIdempotent e ∧
          Nonempty (MoritaEquivalence ℂ (OMA.S_mo_68274.QuantumPlane q) (OMA.S_mo_68274.Block e)) :=
  ⟨-1, by norm_num, ⟨2, by norm_num, by norm_num⟩, SonH.H, inferInstance, inferInstance,
    inferInstance, ⟨inferInstance⟩, SonH.e,
    ⟨e_ne_zero, ⟨e_idem, e_central⟩, e_prim⟩, ⟨morita⟩⟩

end SonH

theorem OMA.solution : type_of% @OMA.S_mo_68274.main := SonH.main_proof
