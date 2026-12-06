import OMAStatements.S_arxiv_2405_02758
import Mathlib

open Finset OMA.S_arxiv_2405_02758

namespace Son68

lemma card_pairs (m : ℕ) : ∑ i : Fin m, (Ioi i).card * 2 = m * (m - 1) := by
  have h : ∀ i : Fin m, (Ioi i).card = m - 1 - i.val := fun i => by simp
  simp_rw [h]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => m - 1 - i) m,
    Finset.sum_range_reflect (fun i => i) m]
  exact Finset.sum_range_id_mul_two m

lemma ang_pow (θ : ℝ) (n : ℕ) : angularPart θ ^ n = angularPart (n * θ) := by
  have h : ∀ t : ℝ, angularPart t = Complex.exp (t * Complex.I) := by
    intro t
    unfold angularPart
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h, h, ← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

lemma sqrt_pow (q n : ℕ) : ((Real.sqrt q : ℝ) : ℂ) ^ n * ((Real.sqrt q : ℝ) : ℂ) ^ n = (q : ℂ) ^ n := by
  rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]
  simp

end Son68

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_02758.main := by
  intro E _ _ α hα q g n hq hn pb hgen hdim e θ hθ D P
  have hsq : ∀ i : Fin pb.dim, e i pb.gen = (e i α) ^ n := fun i => by rw [hgen, map_pow]
  have hD : D = P := by
    have := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
    show algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis) = P
    rw [this]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [hsq, hsq]; ring
  refine ⟨hD, ?_⟩
  have key : ∀ i j : Fin pb.dim, (e i α ^ n - e j α ^ n) ^ 2 =
      (q : ℂ) ^ n * (angularPart (n * θ i) - angularPart (n * θ j)) ^ 2 := by
    intro i j
    rw [hθ i, hθ j, mul_pow, mul_pow, Son68.ang_pow, Son68.ang_pow, ← mul_sub, mul_pow, pow_two (_ ^ n)]
    rw [Son68.sqrt_pow]
  show ∏ i : Fin pb.dim, ∏ j ∈ Ioi i, (e i α ^ n - e j α ^ n) ^ 2 = _
  simp_rw [key]
  simp_rw [Finset.prod_mul_distrib]
  congr 1
  simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  rw [← pow_mul]
  congr 1
  have h1 := Son68.card_pairs pb.dim
  rw [hdim] at h1
  have h2 : (∑ i : Fin pb.dim, (Ioi i).card) * 2 = 2 * g * (2 * g - 1) := by
    rw [Finset.sum_mul]; rw [hdim] at *; exact h1
  have h3 : 2 * g * (2 * g - 1) = 2 * (g * (2 * g - 1)) := by ring
  rw [h3] at h2
  have : ∑ i : Fin pb.dim, (Ioi i).card = g * (2 * g - 1) := by omega
  rw [this]; ring
