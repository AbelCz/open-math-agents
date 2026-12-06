import OMAStatements.S_mo_359733

-- Problem: Rings whose finitely-generated modules are co-hopfian
-- Upstream: formal-conjectures statements/mo-359733.lean:0 (declaration OMA.S_mo_359733.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

open OMA.S_mo_359733

lemma T_xx : T.x * T.x = T.x := rfl
lemma T_xy : T.x * T.y = T.x := rfl
lemma T_yx : T.y * T.x = T.y := rfl
lemma T_yy : T.y * T.y = T.y := rfl
lemma T_1x : (1 : T) * T.x = T.x := rfl
lemma T_x1 : T.x * (1 : T) = T.x := rfl
lemma T_y1 : T.y * (1 : T) = T.y := rfl
lemma T_1y : (1 : T) * T.y = T.y := rfl

lemma decomp (K : Type) [Field K] (a : MonoidAlgebra K T) :
    a = MonoidAlgebra.single (1 : T) (a.coeff 1) + MonoidAlgebra.single T.x (a.coeff T.x)
      + MonoidAlgebra.single T.y (a.coeff T.y) := by
  apply MonoidAlgebra.coeff_injective
  ext g
  have h1 : (1 : T) = T.one := rfl
  cases g <;> simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, h1]

lemma sx_mul (K : Type) [Field K] (r s : K) (g : T) :
    MonoidAlgebra.single T.x r * MonoidAlgebra.single g s = MonoidAlgebra.single (T.x * g) (r * s) :=
  MonoidAlgebra.single_mul_single _ _ _ _

theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by
  intro K _
  have hX : MonoidAlgebra.of K T T.x = MonoidAlgebra.single T.x 1 := rfl
  have hY : MonoidAlgebra.of K T T.y = MonoidAlgebra.single T.y 1 := rfl
  have hne : MonoidAlgebra.single T.x (1 : K) - MonoidAlgebra.single T.y 1 ≠ 0 := by
    intro h
    have := congrArg (fun z : MonoidAlgebra K T => z.coeff T.x) h
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply] at this
  have hd : ∀ a : MonoidAlgebra K T,
      (MonoidAlgebra.single T.x (1 : K) - MonoidAlgebra.single T.y 1) * a *
        (MonoidAlgebra.single T.x (1 : K) - MonoidAlgebra.single T.y 1) = 0 := by
    intro a
    rw [decomp K a]
    simp only [mul_add, add_mul, sub_mul, mul_sub, MonoidAlgebra.single_mul_single]
    simp only [mul_one, one_mul, T_xx, T_xy, T_yx, T_yy]
    abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_antisymm (fun a ha => ?_) bot_le
    rw [Subalgebra.mem_center_iff] at ha
    obtain ⟨c0, c1, c2, rfl⟩ : ∃ c0 c1 c2 : K, a = MonoidAlgebra.single (1 : T) c0 +
        MonoidAlgebra.single T.x c1 + MonoidAlgebra.single T.y c2 := ⟨_, _, _, decomp K a⟩
    have h1 := ha (MonoidAlgebra.single T.x 1)
    have h2 := ha (MonoidAlgebra.single T.y 1)
    simp only [mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one, one_mul,
      T_xx, T_xy, T_yx, T_yy] at h1 h2
    have e1 := congrArg (fun z : MonoidAlgebra K T => z.coeff T.y) h1
    have e2 := congrArg (fun z : MonoidAlgebra K T => z.coeff T.x) h2
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply] at e1 e2
    subst e1 e2
    rw [Algebra.mem_bot]
    refine ⟨c0, ?_⟩
    rw [MonoidAlgebra.coe_algebraMap]
    simp [MonoidAlgebra.single_zero]
  · rw [hX, hY]; exact hd
  · rw [hX, hY]; exact hne
  · intro H
    obtain ⟨b, hb⟩ := H (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y)
    rw [hX, hY] at hb
    rw [hd b] at hb
    exact hne hb
