import OMAStatements.S_mo_291030
import Mathlib

open MvPolynomial OMA.S_mo_291030

lemma apply_eq_sum {d n : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin d → ℝ) (i : Fin n) :
    A x i = ∑ j : Fin d, A (Pi.single j 1) i * x j := by
  have hx : x = ∑ j, x j • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma eval_normForm {d n : ℕ} (p : ℕ) (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin d → ℝ) :
    MvPolynomial.eval x (normForm p A) = ∑ i : Fin n, (A x i) ^ p := by
  unfold normForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_sum, apply_eq_sum A x i]
  simp

lemma normForm_eq_iff {d n : ℕ} (p : ℕ) (A B : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    normForm p A = normForm p B ↔ ∀ x, ∑ i : Fin n, (A x i) ^ p = ∑ i : Fin n, (B x i) ^ p := by
  constructor
  · intro h x
    rw [← eval_normForm, ← eval_normForm, h]
  · intro h
    refine MvPolynomial.funext fun x => ?_
    rw [eval_normForm, eval_normForm, h]

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p hp hpe A B hA hB
  have habs : ∀ y : ℝ, |y| ^ p = y ^ p := fun y => hpe.pow_abs y
  let A' : (Fin d → ℝ) ≃ₗ[ℝ] A.range := LinearEquiv.ofInjective A hA
  let B' : (Fin d → ℝ) ≃ₗ[ℝ] B.range := LinearEquiv.ofInjective B hB
  have hA' : ∀ x, (A' x : Fin n → ℝ) = A x := fun x => rfl
  have hB' : ∀ x, (B' x : Fin n → ℝ) = B x := fun x => rfl
  constructor
  · rintro ⟨e, he⟩
    refine ⟨A'.trans (e.trans B'.symm), ?_⟩
    rw [normForm_eq_iff]
    intro x
    have h1 := he (A' x)
    simp only [habs] at h1
    have h2 : B ((A'.trans (e.trans B'.symm)) x) = (e (A' x) : Fin n → ℝ) := by
      rw [← hB']
      simp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h2]
    rw [h1, hA']
  · rintro ⟨T, hT⟩
    rw [normForm_eq_iff] at hT
    refine ⟨A'.symm.trans (T.trans B'), fun y => ?_⟩
    simp only [habs]
    have h1 := hT (A'.symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    have h2 : A (A'.symm y) = (y : Fin n → ℝ) := by
      rw [← hA']; simp
    rw [h2] at h1
    rw [h1]
    rfl
