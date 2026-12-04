import OMAStatements.S_arxiv_2309_01785
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d hcd h1 h2 u z
  have gen : ∀ (A B Ai Bi : Module.End K V), A * Ai = 1 → B * Bi = 1 →
      A ^ 2 + p • A + c • 1 = 0 → B ^ 2 + q • B + d • 1 = 0 →
      Commute A (A * B + (c * d) • (Bi * Ai)) ∧ Commute B (A * B + (c * d) • (Bi * Ai)) := by
    intro A B Ai Bi hA hB h1 h2
    rw [sq] at h1 h2
    have hAi : c • Ai = -(A + p • 1) := by
      have := congrArg (· * Ai) h1
      simp only [add_mul, mul_assoc, hA, mul_one, smul_mul_assoc, one_mul, zero_mul] at this
      rw [eq_neg_iff_add_eq_zero, ← this]
      abel
    have hBi : d • Bi = -(B + q • 1) := by
      have := congrArg (· * Bi) h2
      simp only [add_mul, mul_assoc, hB, mul_one, smul_mul_assoc, one_mul, zero_mul] at this
      rw [eq_neg_iff_add_eq_zero, ← this]
      abel
    have hz : A * B + (c * d) • (Bi * Ai) = A * B + (B + q • 1) * (A + p • 1) := by
      have : (c * d) • (Bi * Ai) = (d • Bi) * (c • Ai) := by
        rw [smul_mul_smul_comm, mul_comm]
      rw [this, hAi, hBi, neg_mul_neg]
    rw [hz]
    constructor
    · have key : A * (A * B + (B + q • 1) * (A + p • 1)) - (A * B + (B + q • 1) * (A + p • 1)) * A =
          (A * A + p • A + c • 1) * B - B * (A * A + p • A + c • 1) := by
        simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
          smul_add, mul_assoc, smul_smul]
        abel
      rw [h1, zero_mul, mul_zero, sub_zero] at key
      exact sub_eq_zero.1 key
    · have key : B * (A * B + (B + q • 1) * (A + p • 1)) - (A * B + (B + q • 1) * (A + p • 1)) * B =
          (B * B + q • B + d • 1) * A - A * (B * B + q • B + d • 1) := by
        simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
          smul_add, mul_assoc, smul_smul]
        abel
      rw [h2, zero_mul, mul_zero, sub_zero] at key
      exact sub_eq_zero.1 key
  have := gen (a : Module.End K V) (b : Module.End K V) (↑a⁻¹ : Module.End K V)
    (↑b⁻¹ : Module.End K V) (by simp) (by simp) h1 h2
  have hzz : z = (a : Module.End K V) * (b : Module.End K V) +
      (c * d) • ((↑b⁻¹ : Module.End K V) * (↑a⁻¹ : Module.End K V)) := by
    show (↑(a * b) : Module.End K V) + (c * d) • (↑(a * b)⁻¹ : Module.End K V) = _
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  rw [hzz]
  exact this
