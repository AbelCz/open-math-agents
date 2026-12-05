import OMAStatements.S_mo_403787
import Mathlib

open MvPolynomial in
lemma so2_complex (n : ℕ) (p q : MvPolynomial (Fin n) ℂ) (h : p ^ 2 + q ^ 2 = 1) :
    p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
  have hu : IsUnit (p + C Complex.I * q) := by
    refine isUnit_iff_exists_inv.2 ⟨p - C Complex.I * q, ?_⟩
    have : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
      rw [← C_pow]; simp
    calc (p + C Complex.I * q) * (p - C Complex.I * q)
        = p ^ 2 - (C Complex.I) ^ 2 * q ^ 2 := by ring
      _ = 1 := by rw [this]; linear_combination h
  have hu' : IsUnit (p - C Complex.I * q) := by
    refine isUnit_iff_exists_inv.2 ⟨p + C Complex.I * q, ?_⟩
    have : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
      rw [← C_pow]; simp
    calc (p - C Complex.I * q) * (p + C Complex.I * q)
        = p ^ 2 - (C Complex.I) ^ 2 * q ^ 2 := by ring
      _ = 1 := by rw [this]; linear_combination h
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu hu'
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hu'
  have e1 : (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin n) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
  have e2 : (C (1 / (2 * Complex.I) : ℂ) : MvPolynomial (Fin n) ℂ) * (2 * C Complex.I) = 1 := by
    rw [show (2 : MvPolynomial (Fin n) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul, ← C_mul]
    have : (1 / (2 * Complex.I) * (2 * Complex.I) : ℂ) = 1 := by
      apply one_div_mul_cancel; simp
    rw [this]; simp
  have hp : p = C ((1 / 2 : ℂ) * (a + b)) := by
    rw [C_mul, C_add]
    linear_combination (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) * ha.2 +
      (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) * hb.2 - p * e1
  have hq : q = C ((1 / (2 * Complex.I) : ℂ) * (a - b)) := by
    rw [C_mul, C_sub]
    linear_combination (C (1 / (2 * Complex.I) : ℂ) : MvPolynomial (Fin n) ℂ) * ha.2 -
      (C (1 / (2 * Complex.I) : ℂ) : MvPolynomial (Fin n) ℂ) * hb.2 - q * e2
  have key : ∀ c : ℂ, (C c : MvPolynomial (Fin n) ℂ) = C ((C c : MvPolynomial (Fin n) ℂ).coeff 0) := by
    intro c; simp
  exact ⟨by rw [hp]; exact key _, by rw [hq]; exact key _⟩

open MvPolynomial in
lemma so2_real (n : ℕ) (p q : MvPolynomial (Fin n) ℝ) (h : p ^ 2 + q ^ 2 = 1) :
    p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
  have hc := so2_complex n (MvPolynomial.map (algebraMap ℝ ℂ) p) (MvPolynomial.map (algebraMap ℝ ℂ) q)
    (by rw [← map_pow, ← map_pow, ← map_add, h, map_one])
  have hinj : Function.Injective (MvPolynomial.map (algebraMap ℝ ℂ) : MvPolynomial (Fin n) ℝ →+* _) :=
    MvPolynomial.map_injective _ (algebraMap ℝ ℂ).injective
  constructor
  · apply hinj
    rw [map_C]; simpa [MvPolynomial.coeff_map] using hc.1
  · apply hinj
    rw [map_C]; simpa [MvPolynomial.coeff_map] using hc.2

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  exact ⟨fun n p q h => so2_complex n p q h, fun n p q h => so2_real n p q h⟩
