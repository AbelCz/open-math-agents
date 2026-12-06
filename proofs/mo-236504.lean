import OMAStatements.S_mo_236504
import Mathlib

open Polynomial

namespace OMA.S_mo_236504

lemma son56_evalAeval (P : MvPolynomial (Fin 2) ℝ) (a b : ℝ[X]) (x : ℝ) :
    (Polynomial.eval x (MvPolynomial.aeval ![a, b] P)) =
      MvPolynomial.eval ![Polynomial.eval x a, Polynomial.eval x b] P := by
  have h := congrArg (fun φ => φ P) (MvPolynomial.comp_aeval (R := ℝ) (σ := Fin 2) ![a, b] (Polynomial.aeval x : ℝ[X] →ₐ[ℝ] ℝ))
  simp only [AlgHom.comp_apply, Polynomial.aeval_def] at h
  have e : ∀ q : ℝ[X], Polynomial.eval x q = Polynomial.eval₂ (algebraMap ℝ ℝ) x q := fun q => by
    rw [Algebra.algebraMap_self]; rfl
  have hg : (fun i => Polynomial.eval₂ (algebraMap ℝ ℝ) x (![a, b] i)) = ![Polynomial.eval x a, Polynomial.eval x b] := by
    funext i; fin_cases i
    · exact (e _).symm
    · exact (e _).symm
  rw [e, h, hg, MvPolynomial.aeval_def]
  rw [Algebra.algebraMap_self]; rfl

lemma son56_part1 (P : MvPolynomial (Fin 2) ℝ) (hP : ∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) :
    P = 0 := by
  have h1 : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → ∀ x : ℝ, MvPolynomial.eval ![x, y] P = 0 := by
    intro y hy1 hy2
    obtain ⟨t, ht⟩ : ∃ t, Real.cos t = y := ⟨Real.arccos y, Real.cos_arccos hy1 hy2⟩
    have hf : MvPolynomial.aeval ![(Polynomial.X : ℝ[X]), Polynomial.C y] P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinf : Set.Infinite (Set.range fun n : ℕ => t + 2 * Real.pi * n) := by
        apply Set.infinite_range_of_injective
        intro m n h
        have : (m : ℝ) = n := by
          have := Real.pi_pos
          nlinarith [this]
        exact_mod_cast this
      refine hinf.mono ?_
      rintro _ ⟨n, rfl⟩
      show Polynomial.IsRoot _ _
      rw [Polynomial.IsRoot, son56_evalAeval]
      simp only [Polynomial.eval_X, Polynomial.eval_C]
      have := hP (t + 2 * Real.pi * n)
      rwa [show Real.cos (t + 2 * Real.pi * n) = y by
        rw [← ht, show t + 2 * Real.pi * n = t + n * (2 * Real.pi) by ring]; exact (Real.cos_add_nat_mul_two_pi t n)] at this
    intro x
    have := congrArg (Polynomial.eval x) hf
    rw [son56_evalAeval] at this
    simpa using this
  have h2 : ∀ x y : ℝ, MvPolynomial.eval ![x, y] P = 0 := by
    intro x y
    have hg : MvPolynomial.aeval ![(Polynomial.C x : ℝ[X]), Polynomial.X] P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.Icc_infinite (by norm_num : (-1:ℝ) < 1)).mono ?_
      intro c hc
      show Polynomial.IsRoot _ _
      rw [Polynomial.IsRoot, son56_evalAeval]
      simpa using h1 c hc.1 hc.2 x
    have := congrArg (Polynomial.eval y) hg
    rw [son56_evalAeval] at this
    simpa using this
  apply MvPolynomial.funext
  intro v
  have : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [this, h2]; simp

theorem son56_main :
    (∀ P : MvPolynomial (Fin 2) ℝ, (∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) →
        P = 0) ∧
      ¬ ∃ P : MvPolynomial (Fin 2) ℝ,
        ∀ x y : ℝ, MvPolynomial.eval ![x, y] P = 0 ↔ y = Real.cos x := by
  refine ⟨son56_part1, ?_⟩
  rintro ⟨P, hP⟩
  have h0 : P = 0 := son56_part1 P (fun x => (hP x _).2 rfl)
  have := (hP 0 (Real.cos 0 + 1)).1 (by rw [h0]; simp)
  linarith

end OMA.S_mo_236504

theorem OMA.solution : type_of% @OMA.S_mo_236504.main := OMA.S_mo_236504.son56_main
