import OMAStatements.S_arxiv_2406_06094

namespace Fab4AM
open Matrix

theorem key (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B' : Matrix ι ι ℤ) (U V : (Matrix ι ι ℤ)ˣ) (d : ι → ℤ) (n : ℤ)
    (hD : U.val * A * V.val = diagonal d) (hAB : A * B' = n • (1 : Matrix ι ι ℤ)) :
    diagonal d * ((V⁻¹ : (Matrix ι ι ℤ)ˣ).val * B' * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val) =
      n • (1 : Matrix ι ι ℤ) := by
  have h1 : V.val * (V⁻¹ : (Matrix ι ι ℤ)ˣ).val = 1 := Units.mul_inv V
  have h2 : U.val * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val = 1 := Units.mul_inv U
  calc diagonal d * ((V⁻¹ : (Matrix ι ι ℤ)ˣ).val * B' * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val)
      = U.val * A * (V.val * (V⁻¹ : (Matrix ι ι ℤ)ˣ).val) * B' * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val := by
        rw [← hD]; simp only [Matrix.mul_assoc]
    _ = U.val * (A * B') * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val := by
        rw [h1]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = n • (1 : Matrix ι ι ℤ) := by
        rw [hAB, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h2]

theorem entry (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B' : Matrix ι ι ℤ) (U V : (Matrix ι ι ℤ)ˣ) (d : ι → ℤ) (n : ℤ) (last : ι)
    (hD : U.val * A * V.val = diagonal d) (hAB : A * B' = n • (1 : Matrix ι ι ℤ)) :
    d last * ((V⁻¹ : (Matrix ι ι ℤ)ˣ).val * B' * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val) last last = n := by
  have h := congrFun (congrFun (key ι A B' U V d n hD hAB) last) last
  rw [Matrix.diagonal_mul] at h
  rw [h]
  simp

end Fab4AM

open Fab4AM Matrix OMA.S_arxiv_2406_06094 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06094.main := by
  intro ι _ _ A B U V d last hpos hdvd hD hAB
  constructor
  · intro B' n h
    exact ⟨_, (entry ι A B' U V d n last hD h).symm⟩
  · intro p hp
    by_contra hcon
    push_neg at hcon
    have hB : ∀ i j, (p : ℤ) ∣ B i j := by
      intro i j
      obtain ⟨k, v, hv⟩ := hcon j
      have := congrFun hv (some i)
      simp only [Pi.sub_apply, Pi.smul_apply, dualColumn, omittedDirection, smul_eq_mul,
        mul_zero, sub_zero] at this
      exact ⟨v (some i), this⟩
    have hB2 : B = (p : ℤ) • (Matrix.of fun i j => B i j / (p : ℤ)) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      exact (Int.mul_ediv_cancel' (hB i j)).symm
    have h1 := entry ι A B U V d (d last) last hD hAB
    have h2 : ((V⁻¹ : (Matrix ι ι ℤ)ˣ).val * B * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val) last last = 1 := by
      have := hpos last
      have h3 : d last * ((V⁻¹ : (Matrix ι ι ℤ)ˣ).val * B * (U⁻¹ : (Matrix ι ι ℤ)ˣ).val) last last
          = d last * 1 := by rw [h1, mul_one]
      exact mul_left_cancel₀ this.ne' h3
    rw [hB2, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h2
    have h4 : (p : ℤ) ∣ 1 := ⟨_, h2.symm⟩
    have h5 : p ∣ 1 := by exact_mod_cast h4
    exact hp.one_lt.ne' (Nat.dvd_one.mp h5)
