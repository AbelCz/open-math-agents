import OMAStatements.S_arxiv_2608_25975

namespace Fab4AI
open OMA.S_arxiv_2608_25975

theorem clear3 (x y u : ℚ) : ∃ D : ℤ, D ≠ 0 ∧ ∃ X Y U : ℤ,
    (X : ℚ) = x * D ∧ (Y : ℚ) = y * D ∧ (U : ℚ) = u * D := by
  refine ⟨x.den * y.den * u.den, ?_, x.num * y.den * u.den, y.num * x.den * u.den,
    u.num * x.den * y.den, ?_, ?_, ?_⟩
  · have := x.den_nz
    have := y.den_nz
    have := u.den_nz
    positivity
  · push_cast
    rw [← Rat.mul_den_eq_num x]
    ring
  · push_cast
    rw [← Rat.mul_den_eq_num y]
    ring
  · push_cast
    rw [← Rat.mul_den_eq_num u]
    ring

theorem hom_cast (a b c d e f X Y U : ℤ) :
    ((hom a b c d e f X Y U : ℤ) : ℚ) = hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) := by
  unfold hom
  push_cast
  ring

theorem part3 (a b c d e f : ℤ) (h : ∃ x y : ℚ, conic a b c d e f x y = 0) :
    ∃ x y u : ℤ, u ≠ 0 ∧ hom a b c d e f x y u = 0 := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨D, hD, X, Y, U, hX, hY, hU⟩ := clear3 x y 1
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  refine ⟨X, Y, U, ?_, ?_⟩
  · intro h0
    rw [h0] at hU
    simp at hU
    exact hD (by exact_mod_cast hU.symm)
  · have : ((hom a b c d e f X Y U : ℤ) : ℚ) = 0 := by
      rw [hom_cast, hX, hY, hU]
      unfold conic at hxy
      unfold hom
      linear_combination (D : ℚ) ^ 2 * hxy
    exact_mod_cast this

theorem part2 (a b c d e f : ℤ)
    (h : ∃ x y u : ℚ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) :
    ∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0 := by
  obtain ⟨x, y, u, hne, hxy⟩ := h
  obtain ⟨D, hD, X, Y, U, hX, hY, hU⟩ := clear3 x y u
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  refine ⟨X, Y, U, ?_, ?_⟩
  · intro h0
    simp only [Prod.mk.injEq] at h0
    obtain ⟨h1, h2, h3⟩ := h0
    apply hne
    rw [h1] at hX
    rw [h2] at hY
    rw [h3] at hU
    simp only [Int.cast_zero] at hX hY hU
    have e1 : x = 0 := (mul_eq_zero.mp hX.symm).resolve_right hDq
    have e2 : y = 0 := (mul_eq_zero.mp hY.symm).resolve_right hDq
    have e3 : u = 0 := (mul_eq_zero.mp hU.symm).resolve_right hDq
    rw [e1, e2, e3]
  · have : ((hom a b c d e f X Y U : ℤ) : ℚ) = 0 := by
      rw [hom_cast, hX, hY, hU]
      unfold hom at hxy ⊢
      linear_combination (D : ℚ) ^ 2 * hxy
    exact_mod_cast this

theorem part1 (a b c d e f : ℤ)
    (hdet : (2 * a) * (2 * c) * (2 * f) - (2 * a) * e * e - b * b * (2 * f) + b * e * d
      + d * b * e - d * (2 * c) * d ≠ 0)
    (h : ∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) :
    ∃ x y : ℚ, conic a b c d e f x y = 0 := by
  obtain ⟨X, Y, U, hne, hxy⟩ := h
  have hq : hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) = 0 := by
    rw [← hom_cast, hxy, Int.cast_zero]
  by_cases hU : U = 0
  · subst hU
    unfold hom at hq
    simp only [Int.cast_zero, mul_zero, add_zero] at hq
    have hq' : (a : ℚ) * X ^ 2 + b * X * Y + c * Y ^ 2 = 0 := by
      have : (0 : ℚ) ^ 2 = 0 := by norm_num
      rw [this, mul_zero, add_zero] at hq
      exact hq
    by_cases hγ : d * X + e * Y = 0
    · by_cases hα : 2 * a * X + b * Y = 0
      · by_cases hβ : b * X + 2 * c * Y = 0
        · exfalso
          have h1 : ((2 * a) * (2 * c) * (2 * f) - (2 * a) * e * e - b * b * (2 * f) + b * e * d
              + d * b * e - d * (2 * c) * d) * X = 0 := by
            linear_combination (4 * c * f - e ^ 2) * hα + (d * e - 2 * b * f) * hβ
              + (b * e - 2 * c * d) * hγ
          have h2 : ((2 * a) * (2 * c) * (2 * f) - (2 * a) * e * e - b * b * (2 * f) + b * e * d
              + d * b * e - d * (2 * c) * d) * Y = 0 := by
            linear_combination (d * e - 2 * b * f) * hα + (4 * a * f - d ^ 2) * hβ
              + (b * d - 2 * a * e) * hγ
          have hX0 := (mul_eq_zero.mp h1).resolve_left hdet
          have hY0 := (mul_eq_zero.mp h2).resolve_left hdet
          apply hne
          rw [hX0, hY0]
        · have hβq : ((b : ℚ) * X + 2 * c * Y) ≠ 0 := by exact_mod_cast hβ
          have hγq : ((d : ℚ) * X + e * Y) = 0 := by exact_mod_cast hγ
          refine ⟨-((c : ℚ) + e + f) / (b * X + 2 * c * Y) * X,
            -((c : ℚ) + e + f) / (b * X + 2 * c * Y) * Y + 1, ?_⟩
          have hs : -((c : ℚ) + e + f) / (b * X + 2 * c * Y) * (b * X + 2 * c * Y)
              + (c + e + f) = 0 := by
            rw [div_mul_cancel₀ _ hβq]
            ring
          unfold conic
          linear_combination (-((c : ℚ) + e + f) / (b * X + 2 * c * Y)) ^ 2 * hq' + hs
            + (-((c : ℚ) + e + f) / (b * X + 2 * c * Y)) * hγq
      · have hαq : ((2 : ℚ) * a * X + b * Y) ≠ 0 := by exact_mod_cast hα
        have hγq : ((d : ℚ) * X + e * Y) = 0 := by exact_mod_cast hγ
        refine ⟨-((a : ℚ) + d + f) / (2 * a * X + b * Y) * X + 1,
          -((a : ℚ) + d + f) / (2 * a * X + b * Y) * Y, ?_⟩
        have hs : -((a : ℚ) + d + f) / (2 * a * X + b * Y) * (2 * a * X + b * Y)
            + (a + d + f) = 0 := by
          rw [div_mul_cancel₀ _ hαq]
          ring
        unfold conic
        linear_combination (-((a : ℚ) + d + f) / (2 * a * X + b * Y)) ^ 2 * hq' + hs
          + (-((a : ℚ) + d + f) / (2 * a * X + b * Y)) * hγq
    · have hγq : ((d : ℚ) * X + e * Y) ≠ 0 := by exact_mod_cast hγ
      refine ⟨-(f : ℚ) / (d * X + e * Y) * X, -(f : ℚ) / (d * X + e * Y) * Y, ?_⟩
      have hs : -(f : ℚ) / (d * X + e * Y) * (d * X + e * Y) + f = 0 := by
        rw [div_mul_cancel₀ _ hγq]
        ring
      unfold conic
      linear_combination (-(f : ℚ) / (d * X + e * Y)) ^ 2 * hq' + hs
  · have hUq : (U : ℚ) ≠ 0 := by exact_mod_cast hU
    refine ⟨X / U, Y / U, ?_⟩
    have : conic a b c d e f ((X : ℚ) / U) (Y / U) * (U : ℚ) ^ 2 =
        hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) := by
      unfold conic hom
      field_simp
    rw [hq] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hUq)

end Fab4AI

open Fab4AI OMA.S_arxiv_2608_25975 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25975.main := by
  intro a b c d e f _ hdet
  have hd : (!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f] : Matrix (Fin 3) (Fin 3) ℤ).det =
      (2 * a) * (2 * c) * (2 * f) - (2 * a) * e * e - b * b * (2 * f) + b * e * d
      + d * b * e - d * (2 * c) * d := by
    first
      | (simp [Matrix.det_fin_three]; ring)
      | simp [Matrix.det_fin_three]
  rw [hd] at hdet
  refine ⟨⟨fun h => ?_, fun h => part1 a b c d e f hdet h⟩, ⟨fun h => ?_, fun h => part2 a b c d e f h⟩,
    fun h => part3 a b c d e f h⟩
  · obtain ⟨x, y, u, hu, hh⟩ := part3 a b c d e f h
    refine ⟨x, y, u, ?_, hh⟩
    intro h0
    simp only [Prod.mk.injEq] at h0
    exact hu h0.2.2
  · obtain ⟨x, y, u, hne, hh⟩ := h
    refine ⟨x, y, u, ?_, ?_⟩
    · intro h0
      simp only [Prod.mk.injEq] at h0
      apply hne
      obtain ⟨h1, h2, h3⟩ := h0
      have e1 : x = 0 := by exact_mod_cast h1
      have e2 : y = 0 := by exact_mod_cast h2
      have e3 : u = 0 := by exact_mod_cast h3
      rw [e1, e2, e3]
    · rw [← hom_cast, hh, Int.cast_zero]
