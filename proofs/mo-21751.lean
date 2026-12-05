import OMAStatements.S_mo_21751
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  let φ1 : ℂ ⊗[ℝ] ℂ →+* ℂ := (Algebra.TensorProduct.lmul' ℝ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ).toRingHom
  let φ2 : ℂ ⊗[ℝ] ℂ →+* ℂ :=
    (Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ).toAlgHom).toRingHom
  have key : ∀ (φ : ℂ ⊗[ℝ] ℂ →+* ℂ) (g : ℂ →+* ℂ ⊗[ℝ] ℂ),
      Ideal.comap g (RingHom.ker φ) = ⊥ := by
    intro φ g
    have h1 : Ideal.comap g (RingHom.ker φ) = RingHom.ker (φ.comp g) := by
      ext y; simp [RingHom.mem_ker, Ideal.mem_comap]
    rw [h1]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective _)
  let p1 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ1, RingHom.ker_isPrime φ1⟩
  let p2 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ2, RingHom.ker_isPrime φ2⟩
  have heq : p1 = p2 := by
    apply hinj
    refine Prod.ext (PrimeSpectrum.ext ?_) (PrimeSpectrum.ext ?_)
    · simp only [PrimeSpectrum.comap_asIdeal, p1, p2]
      rw [key, key]
    · simp only [PrimeSpectrum.comap_asIdeal, p1, p2]
      rw [key, key]
  have hk : RingHom.ker φ1 = RingHom.ker φ2 := congrArg PrimeSpectrum.asIdeal heq
  let x : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I
  have hx1 : x ∈ RingHom.ker φ1 := by
    simp [RingHom.mem_ker, φ1, x]
  rw [hk, RingHom.mem_ker] at hx1
  simp [φ2, x] at hx1
