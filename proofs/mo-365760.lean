import OMAStatements.S_mo_365760
import Mathlib.GroupTheory.CoprodI

open OMA.S_mo_365760
open scoped Pointwise

lemma son52_Asmul (v : Fin 2 → ℤ) : A • v = ![v 0 + 2 * v 1, v 1] := by
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma son52_Bsmul (v : Fin 2 → ℤ) : B • v = ![v 0, 2 * v 0 + v 1] := by
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma son52_Apow (n : ℤ) (v : Fin 2 → ℤ) : A ^ n • v = ![v 0 + 2 * n * v 1, v 1] := by
  induction n using Int.induction_on generalizing v with
  | zero => ext i; fin_cases i <;> simp
  | succ n ih =>
    rw [zpow_add_one, mul_smul, son52_Asmul, ih]
    ext i; fin_cases i <;> simp <;> ring
  | pred n ih =>
    have h : A ^ (-(n : ℤ) - 1) • v = A ^ (-(n : ℤ)) • (A⁻¹ • v) := by
      rw [← mul_smul]; congr 1; rw [zpow_sub_one]
    rw [h]
    have h2 : A⁻¹ • v = ![v 0 - 2 * v 1, v 1] := by
      have : A • ![v 0 - 2 * v 1, v 1] = v := by
        rw [son52_Asmul]; ext i; fin_cases i <;> simp
      rw [← this, inv_smul_smul]; simp [this]
    rw [h2, ih]
    ext i; fin_cases i <;> simp <;> ring

lemma son52_Bpow (n : ℤ) (v : Fin 2 → ℤ) : B ^ n • v = ![v 0, v 1 + 2 * n * v 0] := by
  induction n using Int.induction_on generalizing v with
  | zero => ext i; fin_cases i <;> simp
  | succ n ih =>
    rw [zpow_add_one, mul_smul, son52_Bsmul, ih]
    ext i; fin_cases i <;> simp <;> ring
  | pred n ih =>
    have h : B ^ (-(n : ℤ) - 1) • v = B ^ (-(n : ℤ)) • (B⁻¹ • v) := by
      rw [← mul_smul]; congr 1; rw [zpow_sub_one]
    rw [h]
    have h2 : B⁻¹ • v = ![v 0, v 1 - 2 * v 0] := by
      have : B • ![v 0, v 1 - 2 * v 0] = v := by
        rw [son52_Bsmul]; ext i; fin_cases i <;> simp
      rw [← this, inv_smul_smul]; simp [this]
    rw [h2, ih]
    ext i; fin_cases i <;> simp <;> ring

def son52_X : Fin 2 → Set (Fin 2 → ℤ)
  | 0 => {v | |v 1| < |v 0|}
  | 1 => {v | |v 0| < |v 1|}

lemma son52_key (n x y : ℤ) (hn : n ≠ 0) (h : |x| < |y|) : |y| < |x + 2 * n * y| := by
  have h1 : 1 ≤ |n| := Int.one_le_abs hn
  have h2 : 2 * |y| ≤ |2 * n * y| := by
    rw [abs_mul, abs_mul, abs_two]; nlinarith [abs_nonneg y]
  have h3 : |2 * n * y| ≤ |x + 2 * n * y| + |x| := by
    have := abs_sub (x + 2 * n * y) x
    simpa using this
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  have : FreeGroup.lift ![A, B] =
      (Monoid.CoprodI.lift fun i : Fin 2 => FreeGroup.lift fun _ : Unit => ![A, B] i).comp
        (freeGroupEquivCoprodI (ι := Fin 2)).toMonoidHom := by
    ext i
    simp
  rw [this, MonoidHom.coe_comp]
  refine Function.Injective.comp ?_ (MulEquiv.injective freeGroupEquivCoprodI)
  refine Monoid.CoprodI.lift_injective_of_ping_pong
    (fun i : Fin 2 => FreeGroup.lift fun _ : Unit => ![A, B] i) (Or.inr ⟨0, ?_⟩)
    son52_X ?_ ?_ ?_
  · rw [Cardinal.mk_congr FreeGroup.freeGroupUnitEquivInt, Cardinal.mk_int]
    exact_mod_cast (Cardinal.natCast_lt_aleph0 (n := 3)).le
  · intro i; fin_cases i
    · exact ⟨![1, 0], by simp [son52_X]⟩
    · exact ⟨![0, 1], by simp [son52_X]⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    fin_cases i <;> fin_cases j <;> simp at hij <;> intro v hv hv' <;> simp [son52_X] at hv hv' <;> omega
  · rintro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n hne1
    have hn : n ≠ 0 := by
      rintro rfl
      apply hne1
      simp [FreeGroup.freeGroupUnitEquivInt]
    change (FreeGroup.lift fun _ : Unit => ![A, B] i) (FreeGroup.of () ^ n) • son52_X j ⊆ son52_X i
    simp only [map_zpow, FreeGroup.lift_apply_of]
    rintro _ ⟨v, hv, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · simp only [Matrix.cons_val_zero]
      show A ^ n • v ∈ son52_X 0
      rw [son52_Apow]
      have := son52_key n (v 0) (v 1) hn hv
      simpa [son52_X] using this
    · simp only [Matrix.cons_val_one]
      show B ^ n • v ∈ son52_X 1
      rw [son52_Bpow]
      have := son52_key n (v 1) (v 0) hn hv
      simpa [son52_X] using this
