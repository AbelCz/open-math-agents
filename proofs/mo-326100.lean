import OMAStatements.S_mo_326100
import Mathlib

namespace Fab3

open scoped TensorProduct

lemma hyp (K : Type) [Field K] [Algebra ℝ K] :
    Nontrivial (ℂ ⊗[ℝ] K) ∧ IsReduced (ℂ ⊗[ℝ] K) := by
  let eqv : ℂ ⊗[ℝ] K ≃ₐ[ℝ] K ⊗[ℝ] ℂ := Algebra.TensorProduct.comm ℝ ℂ K
  haveI : Algebra.FormallyUnramified ℝ ℂ := Algebra.FormallyUnramified.of_isSeparable ℝ ℂ
  haveI red : IsReduced (K ⊗[ℝ] ℂ) := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[ℝ] ℂ)
  haveI nt : Nontrivial (K ⊗[ℝ] ℂ) := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [Module.finrank_baseChange, Complex.finrank_real_complex]
    norm_num
  exact ⟨eqv.symm.injective.nontrivial, isReduced_of_injective eqv.toRingHom eqv.injective⟩

abbrev Q := ℂ ⧸ (⊥ : Ideal ℂ)

noncomputable def q : Q →ₐ[ℝ] ℂ := Ideal.Quotient.liftₐ ⊥ (AlgHom.id ℝ ℂ) (by simp)

noncomputable def ψ1 : Q ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.lift q (AlgHom.id ℝ ℂ) (fun _ _ => Commute.all _ _)

noncomputable def ψ2 : Q ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.lift ((Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp q) (AlgHom.id ℝ ℂ)
    (fun _ _ => Commute.all _ _)

noncomputable def w : Q ⊗[ℝ] ℂ := (Ideal.Quotient.mk ⊥ Complex.I : Q) ⊗ₜ[ℝ] Complex.I

noncomputable def e : Q ⊗[ℝ] ℂ := algebraMap ℝ (Q ⊗[ℝ] ℂ) (1 / 2) * (w + 1)

lemma w_sq : w * w = 1 := by
  unfold w
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, Complex.I_mul_I, map_neg, map_one,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  rfl

lemma two_c : 2 * algebraMap ℝ (Q ⊗[ℝ] ℂ) (1 / 2) = 1 := by
  rw [show (2 : Q ⊗[ℝ] ℂ) = algebraMap ℝ (Q ⊗[ℝ] ℂ) 2 from (map_ofNat _ 2).symm, ← map_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, map_one]

lemma e_mul : e * (1 - e) = 0 := by
  unfold e
  linear_combination (-(algebraMap ℝ (Q ⊗[ℝ] ℂ) (1 / 2)) ^ 2) * w_sq +
    (-(algebraMap ℝ (Q ⊗[ℝ] ℂ) (1 / 2) * (w + 1))) * two_c

lemma q_I : q (Ideal.Quotient.mk ⊥ Complex.I) = Complex.I := by
  rfl

lemma ψ1_e : ψ1 e = 0 := by
  have h1 : ψ1 w = Complex.I * Complex.I := by
    simp [ψ1, w, Algebra.TensorProduct.lift_tmul, q_I]
  simp only [e, map_mul, map_add, map_one, AlgHom.commutes, h1, Complex.I_mul_I]
  simp

lemma ψ2_e : ψ2 e = 1 := by
  have h1 : ψ2 w = -Complex.I * Complex.I := by
    simp [ψ2, w, Algebra.TensorProduct.lift_tmul, q_I]
  simp only [e, map_mul, map_add, map_one, AlgHom.commutes, h1, neg_mul, Complex.I_mul_I, neg_neg]
  simp
  norm_num

theorem disc : ¬ IsConnected (Set.univ : Set (PrimeSpectrum (Q ⊗[ℝ] ℂ))) := by
  intro hc
  haveI : PreconnectedSpace (PrimeSpectrum (Q ⊗[ℝ] ℂ)) := ⟨hc.isPreconnected⟩
  have hclopen := PrimeSpectrum.isClopen_basicOpen_of_mul_add e (1 - e) e_mul (by ring)
  let p1 : PrimeSpectrum (Q ⊗[ℝ] ℂ) := ⟨RingHom.ker ψ1.toRingHom, RingHom.ker_isPrime _⟩
  let p2 : PrimeSpectrum (Q ⊗[ℝ] ℂ) := ⟨RingHom.ker ψ2.toRingHom, RingHom.ker_isPrime _⟩
  have h1 : p1 ∉ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (Q ⊗[ℝ] ℂ))) := by
    intro h
    exact (PrimeSpectrum.mem_basicOpen _ _).mp h (RingHom.mem_ker.mpr ψ1_e)
  have h2 : p2 ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (Q ⊗[ℝ] ℂ))) := by
    apply (PrimeSpectrum.mem_basicOpen _ _).mpr
    intro h
    have := RingHom.mem_ker.mp h
    change ψ2 e = 0 at this
    rw [ψ2_e] at this
    exact one_ne_zero this
  rcases isClopen_iff.mp hclopen with h | h
  · rw [h] at h2; exact h2
  · rw [h] at h1; exact h1 (Set.mem_univ _)

end Fab3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326100.main) := by
  intro H
  obtain ⟨I, hI, -, hconn⟩ := H ℝ ℂ (fun K _ _ => Fab3.hyp K)
  have hI0 : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI
  subst hI0
  exact Fab3.disc (hconn ℂ)
