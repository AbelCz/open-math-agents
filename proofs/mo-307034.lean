import OMAStatements.S_mo_307034
import Mathlib

-- Problem: Intersection of two varieties in $\mathbf{F}_q^n$
-- Upstream: formal-conjectures statements/mo-307034.lean:0 (declaration OMA.S_mo_307034.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- DISPROOF. Counterexample with q = 11, n = 4:
--   E' = F_11[t]/(t^3 + 4 t^2 + 1), E = F_11[t]/(t^4 + 4 t^3 + 1), both realised concretely
--   on coordinate vectors, and L(a,b,c) = (3a+4b+8c, 2a+3b+8c, 6c, 7c).
--   No y in E' has N(y) = 1 and N(L y) = 1 (checked by kernel decide over the 1331 elements).

namespace OMA.MO307034

instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

def N3p (a b c : ZMod 11) : ZMod 11 :=
  a^3 - 4*a^2*b + 16*a^2*c + 3*a*b*c - 8*a*c^2 - b^3 + 4*b^2*c + c^3

def mul3 (x y : Fin 3 → ZMod 11) : Fin 3 → ZMod 11 :=
  ![x 0*y 0 - x 1*y 2 - x 2*y 1 + 4*x 2*y 2,
    x 0*y 1 + x 1*y 0 - x 2*y 2,
    x 0*y 2 + x 1*y 1 - 4*x 1*y 2 + x 2*y 0 - 4*x 2*y 1 + 16*x 2*y 2]

def adj3 (x : Fin 3 → ZMod 11) : Fin 3 → ZMod 11 :=
  ![x 0^2 - 4*x 0*x 1 + 16*x 0*x 2 + x 1*x 2 - 4*x 2^2,
    -x 0*x 1 + 4*x 1^2 - 16*x 1*x 2 - x 2^2,
    -x 0*x 2 + x 1^2 - 4*x 1*x 2]

def one3 : Fin 3 → ZMod 11 := ![1, 0, 0]

def N4p (a b c d : ZMod 11) : ZMod 11 :=
  a^4 - 4*a^3*b + 16*a^3*c - 64*a^3*d + 4*a^2*b*d + 2*a^2*c^2 - 20*a^2*c*d + 48*a^2*d^2 - 4*a*b^2*c + 4*a*b^2*d + 12*a*b*c^2 - 48*a*b*c*d + 4*a*c*d^2 - 12*a*d^3 + b^4 - 4*b^3*c + 16*b^3*d + 2*b^2*d^2 - 4*b*c^2*d + 12*b*c*d^2 + c^4 - 4*c^3*d + d^4

def mul4 (x y : Fin 4 → ZMod 11) : Fin 4 → ZMod 11 :=
  ![x 0*y 0 - x 1*y 3 - x 2*y 2 + 4*x 2*y 3 - x 3*y 1 + 4*x 3*y 2 - 16*x 3*y 3,
    x 0*y 1 + x 1*y 0 - x 2*y 3 - x 3*y 2 + 4*x 3*y 3,
    x 0*y 2 + x 1*y 1 + x 2*y 0 - x 3*y 3,
    x 0*y 3 + x 1*y 2 - 4*x 1*y 3 + x 2*y 1 - 4*x 2*y 2 + 16*x 2*y 3 + x 3*y 0 - 4*x 3*y 1 + 16*x 3*y 2 - 64*x 3*y 3]

def adj4 (x : Fin 4 → ZMod 11) : Fin 4 → ZMod 11 :=
  ![x 0^3 - 4*x 0^2*x 1 + 16*x 0^2*x 2 - 64*x 0^2*x 3 + 2*x 0*x 1*x 3 + x 0*x 2^2 - 12*x 0*x 2*x 3 + 32*x 0*x 3^2 - x 1^2*x 2 + 4*x 1*x 2^2 - 16*x 1*x 2*x 3 + x 2*x 3^2 - 4*x 3^3,
    -x 0^2*x 1 + 4*x 0*x 1^2 - 16*x 0*x 1*x 2 + 64*x 0*x 1*x 3 - 2*x 0*x 2*x 3 + 4*x 0*x 3^2 - x 1^2*x 3 + x 1*x 2^2 + 4*x 1*x 2*x 3 - 16*x 1*x 3^2 - 4*x 2^3 + 16*x 2^2*x 3 - x 3^3,
    -x 0^2*x 2 + x 0*x 1^2 + 4*x 0*x 1*x 2 - 16*x 0*x 2^2 + 64*x 0*x 2*x 3 - x 0*x 3^2 - 4*x 1^3 + 16*x 1^2*x 2 - 64*x 1^2*x 3 + 2*x 1*x 2*x 3 - 8*x 1*x 3^2 - x 2^3 + 8*x 2^2*x 3 - 16*x 2*x 3^2,
    -x 0^2*x 3 + 2*x 0*x 1*x 2 - 4*x 0*x 1*x 3 - 4*x 0*x 2^2 + 16*x 0*x 2*x 3 - x 1^3 + 4*x 1^2*x 2 - 16*x 1^2*x 3 - x 1*x 3^2 + x 2^2*x 3 - 4*x 2*x 3^2]

def one4 : Fin 4 → ZMod 11 := ![1, 0, 0, 0]

theorem mul3_assoc (x y z : Fin 3 → ZMod 11) : mul3 (mul3 x y) z = mul3 x (mul3 y z) := by
  funext i; fin_cases i <;> simp [mul3] <;> ring

theorem mul3_comm (x y : Fin 3 → ZMod 11) : mul3 x y = mul3 y x := by
  funext i; fin_cases i <;> simp [mul3] <;> ring

theorem mul3_one (x : Fin 3 → ZMod 11) : mul3 x one3 = x := by
  funext i; fin_cases i <;> simp [mul3, one3]

theorem mul3_add (x y z : Fin 3 → ZMod 11) : mul3 x (y + z) = mul3 x y + mul3 x z := by
  funext i; fin_cases i <;> simp [mul3] <;> ring

theorem mul3_zero (x : Fin 3 → ZMod 11) : mul3 x 0 = 0 := by
  funext i; fin_cases i <;> simp [mul3]

theorem mul3_smul (c : ZMod 11) (x y : Fin 3 → ZMod 11) : mul3 x (c • y) = c • mul3 x y := by
  funext i; fin_cases i <;> simp [mul3] <;> ring

theorem mul3_adj (x : Fin 3 → ZMod 11) : mul3 x (adj3 x) = N3p (x 0) (x 1) (x 2) • one3 := by
  funext i; fin_cases i <;> simp [mul3, adj3, one3, N3p] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem nz3 : ∀ a b c : ZMod 11, N3p a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by decide

theorem nz3' (x : Fin 3 → ZMod 11) (h : N3p (x 0) (x 1) (x 2) = 0) : x = 0 := by
  obtain ⟨h0, h1, h2⟩ := nz3 _ _ _ h
  funext i; fin_cases i <;> simp [h0, h1, h2]

theorem add_mul3 (x y z : Fin 3 → ZMod 11) : mul3 (x + y) z = mul3 x z + mul3 y z := by
  rw [mul3_comm, mul3_add, mul3_comm z x, mul3_comm z y]

theorem smul_mul3 (c : ZMod 11) (x y : Fin 3 → ZMod 11) : mul3 (c • x) y = c • mul3 x y := by
  rw [mul3_comm, mul3_smul, mul3_comm]

theorem mul3_inv (x : Fin 3 → ZMod 11) (hx : x ≠ 0) :
    mul3 x ((N3p (x 0) (x 1) (x 2))⁻¹ • adj3 x) = one3 := by
  have hN : N3p (x 0) (x 1) (x 2) ≠ 0 := fun h => hx (nz3' x h)
  rw [mul3_smul, mul3_adj, smul_smul, inv_mul_cancel₀ hN, one_smul]

theorem inv3_zero : (N3p 0 0 0)⁻¹ • adj3 0 = (0 : Fin 3 → ZMod 11) := by
  funext i; fin_cases i <;> simp [adj3]

def E3 : Type := Fin 3 → ZMod 11

instance instCommRingE3 : CommRing E3 :=
  { (inferInstance : AddCommGroup (Fin 3 → ZMod 11)) with
    mul := mul3
    one := one3
    mul_assoc := mul3_assoc
    mul_comm := mul3_comm
    mul_one := mul3_one
    one_mul := fun x => (mul3_comm one3 x).trans (mul3_one x)
    left_distrib := mul3_add
    right_distrib := add_mul3
    zero_mul := fun x => (mul3_comm 0 x).trans (mul3_zero x)
    mul_zero := mul3_zero }

instance instFieldE3 : Field E3 :=
  { instCommRingE3 with
    inv := fun x => (N3p (x 0) (x 1) (x 2))⁻¹ • adj3 x
    exists_pair_ne := ⟨(0 : Fin 3 → ZMod 11), one3, by
      intro h; have := congrFun h 0; simp [one3] at this⟩
    mul_inv_cancel := mul3_inv
    inv_zero := inv3_zero
    nnqsmul := _
    qsmul := _ }

abbrev modE3 : Module (ZMod 11) E3 := inferInstanceAs (Module (ZMod 11) (Fin 3 → ZMod 11))

instance instAlgebraE3 : Algebra (ZMod 11) E3 :=
  @Algebra.ofModule (ZMod 11) E3 _ _ modE3
    (fun c x y => smul_mul3 c x y)
    (fun c x y => mul3_smul c x y)

theorem finrank3 : Module.finrank (ZMod 11) E3 = 3 :=
  Module.finrank_fin_fun (ZMod 11)

def cf3 (y : E3) : Fin 3 → ZMod 11 := y

theorem norm3 (y : E3) : Algebra.norm (ZMod 11) y = N3p (cf3 y 0) (cf3 y 1) (cf3 y 2) := by
  let e : E3 ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) := LinearEquiv.refl (ZMod 11) E3
  let b : Module.Basis (Fin 3) (ZMod 11) E3 := Module.Basis.ofEquivFun e
  refine (Algebra.norm_eq_matrix_det b y).trans ?_
  rw [Matrix.det_fin_three]
  simp only [Algebra.leftMulMatrix_eq_repr_mul]
  have h : ∀ (j i : Fin 3), (b.repr (y * b j)) i = mul3 (cf3 y) (Pi.single j 1) i := fun j i => by
    rw [Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]; rfl
  simp only [h]
  simp [mul3, N3p]
  ring

theorem mul4_assoc (x y z : Fin 4 → ZMod 11) : mul4 (mul4 x y) z = mul4 x (mul4 y z) := by
  funext i; fin_cases i <;> simp [mul4] <;> ring

theorem mul4_comm (x y : Fin 4 → ZMod 11) : mul4 x y = mul4 y x := by
  funext i; fin_cases i <;> simp [mul4] <;> ring

theorem mul4_one (x : Fin 4 → ZMod 11) : mul4 x one4 = x := by
  funext i; fin_cases i <;> simp [mul4, one4]

theorem mul4_add (x y z : Fin 4 → ZMod 11) : mul4 x (y + z) = mul4 x y + mul4 x z := by
  funext i; fin_cases i <;> simp [mul4] <;> ring

theorem mul4_zero (x : Fin 4 → ZMod 11) : mul4 x 0 = 0 := by
  funext i; fin_cases i <;> simp [mul4]

theorem mul4_smul (c : ZMod 11) (x y : Fin 4 → ZMod 11) : mul4 x (c • y) = c • mul4 x y := by
  funext i; fin_cases i <;> simp [mul4] <;> ring

theorem mul4_adj (x : Fin 4 → ZMod 11) : mul4 x (adj4 x) = N4p (x 0) (x 1) (x 2) (x 3) • one4 := by
  funext i; fin_cases i <;> simp [mul4, adj4, one4, N4p] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem nz4 : ∀ a b c d : ZMod 11, N4p a b c d = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by decide

theorem nz4' (x : Fin 4 → ZMod 11) (h : N4p (x 0) (x 1) (x 2) (x 3) = 0) : x = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := nz4 _ _ _ _ h
  funext i; fin_cases i <;> simp [h0, h1, h2, h3]

theorem add_mul4 (x y z : Fin 4 → ZMod 11) : mul4 (x + y) z = mul4 x z + mul4 y z := by
  rw [mul4_comm, mul4_add, mul4_comm z x, mul4_comm z y]

theorem smul_mul4 (c : ZMod 11) (x y : Fin 4 → ZMod 11) : mul4 (c • x) y = c • mul4 x y := by
  rw [mul4_comm, mul4_smul, mul4_comm]

theorem mul4_inv (x : Fin 4 → ZMod 11) (hx : x ≠ 0) :
    mul4 x ((N4p (x 0) (x 1) (x 2) (x 3))⁻¹ • adj4 x) = one4 := by
  have hN : N4p (x 0) (x 1) (x 2) (x 3) ≠ 0 := fun h => hx (nz4' x h)
  rw [mul4_smul, mul4_adj, smul_smul, inv_mul_cancel₀ hN, one_smul]

theorem inv4_zero : (N4p 0 0 0 0)⁻¹ • adj4 0 = (0 : Fin 4 → ZMod 11) := by
  funext i; fin_cases i <;> simp [adj4]

def E4 : Type := Fin 4 → ZMod 11

instance instCommRingE4 : CommRing E4 :=
  { (inferInstance : AddCommGroup (Fin 4 → ZMod 11)) with
    mul := mul4
    one := one4
    mul_assoc := mul4_assoc
    mul_comm := mul4_comm
    mul_one := mul4_one
    one_mul := fun x => (mul4_comm one4 x).trans (mul4_one x)
    left_distrib := mul4_add
    right_distrib := add_mul4
    zero_mul := fun x => (mul4_comm 0 x).trans (mul4_zero x)
    mul_zero := mul4_zero }

instance instFieldE4 : Field E4 :=
  { instCommRingE4 with
    inv := fun x => (N4p (x 0) (x 1) (x 2) (x 3))⁻¹ • adj4 x
    exists_pair_ne := ⟨(0 : Fin 4 → ZMod 11), one4, by
      intro h; have := congrFun h 0; simp [one4] at this⟩
    mul_inv_cancel := mul4_inv
    inv_zero := inv4_zero
    nnqsmul := _
    qsmul := _ }

abbrev modE4 : Module (ZMod 11) E4 := inferInstanceAs (Module (ZMod 11) (Fin 4 → ZMod 11))

instance instAlgebraE4 : Algebra (ZMod 11) E4 :=
  @Algebra.ofModule (ZMod 11) E4 _ _ modE4
    (fun c x y => smul_mul4 c x y)
    (fun c x y => mul4_smul c x y)

theorem finrank4 : Module.finrank (ZMod 11) E4 = 4 :=
  Module.finrank_fin_fun (ZMod 11)

def cf4 (y : E4) : Fin 4 → ZMod 11 := y

theorem norm4 (y : E4) : Algebra.norm (ZMod 11) y = N4p (cf4 y 0) (cf4 y 1) (cf4 y 2) (cf4 y 3) := by
  let e : E4 ≃ₗ[ZMod 11] (Fin 4 → ZMod 11) := LinearEquiv.refl (ZMod 11) E4
  let b : Module.Basis (Fin 4) (ZMod 11) E4 := Module.Basis.ofEquivFun e
  refine (Algebra.norm_eq_matrix_det b y).trans ?_
  have h : ∀ (j i : Fin 4), (b.repr (y * b j)) i = mul4 (cf4 y) (Pi.single j 1) i := fun j i => by
    rw [Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]; rfl
  have hM : Algebra.leftMulMatrix b y = Matrix.of (fun i j => mul4 (cf4 y) (Pi.single j 1) i) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    exact h j i
  rw [hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, mul4, N4p]
  ring


def Lfun (y : Fin 3 → ZMod 11) : Fin 4 → ZMod 11 :=
  ![3 * y 0 + 4 * y 1 + 8 * y 2, 2 * y 0 + 3 * y 1 + 8 * y 2, 6 * y 2, 7 * y 2]

theorem Lfun_add (x y : Fin 3 → ZMod 11) : Lfun (x + y) = Lfun x + Lfun y := by
  funext i; fin_cases i <;> simp [Lfun] <;> ring

theorem Lfun_smul (c : ZMod 11) (x : Fin 3 → ZMod 11) : Lfun (c • x) = c • Lfun x := by
  funext i; fin_cases i <;> simp [Lfun] <;> ring

theorem Lker : ∀ a b c : ZMod 11, 3 * a + 4 * b + 8 * c = 0 → 2 * a + 3 * b + 8 * c = 0 →
    7 * c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by decide

theorem Lfun_inj (x y : Fin 3 → ZMod 11) (h : Lfun x = Lfun y) : x = y := by
  have h0 : 3 * x 0 + 4 * x 1 + 8 * x 2 = 3 * y 0 + 4 * y 1 + 8 * y 2 := congrFun h 0
  have h1 : 2 * x 0 + 3 * x 1 + 8 * x 2 = 2 * y 0 + 3 * y 1 + 8 * y 2 := congrFun h 1
  have h3 : 7 * x 2 = 7 * y 2 := congrFun h 3
  obtain ⟨k0, k1, k2⟩ := Lker (x 0 - y 0) (x 1 - y 1) (x 2 - y 2)
    (by linear_combination h0) (by linear_combination h1) (by linear_combination h3)
  funext i; fin_cases i
  · exact sub_eq_zero.mp k0
  · exact sub_eq_zero.mp k1
  · exact sub_eq_zero.mp k2

def L : E3 →ₗ[ZMod 11] E4 :=
  { toFun := Lfun
    map_add' := Lfun_add
    map_smul' := Lfun_smul }

theorem L_inj : Function.Injective L := fun x y h => Lfun_inj x y h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem key : ∀ a b c : ZMod 11, ¬ (N3p a b c = 1 ∧
    N4p (3 * a + 4 * b + 8 * c) (2 * a + 3 * b + 8 * c) (6 * c) (7 * c) = 1) := by decide

theorem cfL (y : E3) (i : Fin 4) : cf4 (L y) i = Lfun (cf3 y) i := rfl

end OMA.MO307034

open OMA.MO307034

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307034.main) := by
  intro h
  obtain ⟨y, h1, h2⟩ := h (ZMod 11) E4 E3 4 (le_refl 4) finrank4 finrank3 L L_inj
  rw [norm3] at h1
  rw [norm4] at h2
  simp only [cfL] at h2
  simp [Lfun] at h2
  exact key _ _ _ ⟨h1, h2⟩
