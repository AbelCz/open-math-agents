import OMAStatements.S_mo_273981
import Mathlib

open Matrix Polynomial MvPolynomial

namespace OMA.S_mo_273981

theorem eqn : involutionEq 1 1 0 0 = (Polynomial.C (MvPolynomial.X (0,0,0) : MvPolynomial (CoeffIdx 1 1) ℂ)
   - Polynomial.C (MvPolynomial.X (0,0,1)) * Polynomial.X) * (Polynomial.C (MvPolynomial.X (0,0,0)) + Polynomial.C (MvPolynomial.X (0,0,1)) * Polynomial.X) - 1 := by
  have hm : ∀ c : MvPolynomial (CoeffIdx 1 1) ℂ, Polynomial.monomial 1 c = Polynomial.C c * Polynomial.X := fun c => by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  simp [involutionEq, genericMatrix, Matrix.mul_apply, Fin.sum_univ_succ, hm]
  left
  ring

theorem hsq : (MvPolynomial.X (0,0,1) : MvPolynomial (CoeffIdx 1 1) ℂ)^2 ∈ involutionIdeal 1 1 := by
  have h : -(MvPolynomial.X (0,0,1) : MvPolynomial (CoeffIdx 1 1) ℂ)^2 = Polynomial.coeff (involutionEq 1 1 0 0) 2 := by
    rw [eqn]
    have : (Polynomial.C (MvPolynomial.X (0,0,0) : MvPolynomial (CoeffIdx 1 1) ℂ)
   - Polynomial.C (MvPolynomial.X (0,0,1)) * Polynomial.X) * (Polynomial.C (MvPolynomial.X (0,0,0)) + Polynomial.C (MvPolynomial.X (0,0,1)) * Polynomial.X) - 1 = Polynomial.C (MvPolynomial.X (0,0,0)^2 - 1) - Polynomial.C ((MvPolynomial.X (0,0,1))^2) * Polynomial.X^2 := by
      simp only [map_sub, map_pow, map_one]; ring
    rw [this]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  have : -(MvPolynomial.X (0,0,1) : MvPolynomial (CoeffIdx 1 1) ℂ)^2 ∈ involutionIdeal 1 1 :=
    h ▸ Ideal.subset_span ⟨0, 0, 2, rfl⟩
  simpa using (Ideal.neg_mem_iff _).mp this

theorem hne : (MvPolynomial.X (0,0,1) : MvPolynomial (CoeffIdx 1 1) ℂ) ∉ involutionIdeal 1 1 := by
  let φ : MvPolynomial (CoeffIdx 1 1) ℂ →ₐ[ℂ] DualNumber ℂ :=
    MvPolynomial.aeval (fun i => if i.2.2 = 0 then 1 else DualNumber.eps)
  have hA : φ.toRingHom (MvPolynomial.X (0,0,0)) = 1 := by simp [φ]
  have hB : φ.toRingHom (MvPolynomial.X (0,0,1)) = DualNumber.eps := by simp [φ]
  have hle : involutionIdeal 1 1 ≤ RingHom.ker φ := by
    rw [involutionIdeal, Ideal.span_le]
    rintro z ⟨i, j, d, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have : φ (Polynomial.coeff (involutionEq 1 1 0 0) d) = Polynomial.coeff (Polynomial.map φ.toRingHom (involutionEq 1 1 0 0)) d := by
      rw [Polynomial.coeff_map]; rfl
    rw [this, eqn]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, hA, hB]
    have e : (Polynomial.C (1 : DualNumber ℂ) - Polynomial.C DualNumber.eps * Polynomial.X) * (Polynomial.C 1 + Polynomial.C DualNumber.eps * Polynomial.X) - 1 = - (Polynomial.C (DualNumber.eps * DualNumber.eps) * Polynomial.X ^ 2) := by
      rw [map_mul]; simp only [map_one]; ring
    rw [e, DualNumber.eps_mul_eps]
    simp
  intro h
  have := hle h
  simp [φ] at this
  have h2 := congrArg TrivSqZeroExt.snd this
  simp at h2


end OMA.S_mo_273981

open OMA.S_mo_273981 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273981.main) := by
  intro h
  have hr := h 1 1
  have h0 := hr.eq_zero (Ideal.Quotient.mk (involutionIdeal 1 1) (MvPolynomial.X (0,0,1))) ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hsq⟩
  exact hne (Ideal.Quotient.eq_zero_iff_mem.mp h0)
