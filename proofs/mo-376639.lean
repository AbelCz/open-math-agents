import OMAStatements.S_mo_376639

-- Problem: Eigenvalues and eigenvectors of the exceptional simple Lie group E6, E7, E8
-- Upstream: formal-conjectures statements/mo-376639.lean:0 (declaration OMA.S_mo_376639.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

open OMA.S_mo_376639 Polynomial

namespace SON5

lemma d6 {R : Type*} [CommRing R] (a : R) :
    (!![a,1,0,0,0,0; 1,a,1,0,0,0; 0,1,a,1,0,1; 0,0,1,a,1,0; 0,0,0,1,a,0; 0,0,1,0,0,a] : Matrix (Fin 6) (Fin 6) R).det
      = a^6 - 5*a^4 + 5*a^2 - 1 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

lemma charm : cartanE6.charmatrix =
    !![X-2,1,0,0,0,0; 1,X-2,1,0,0,0; 0,1,X-2,1,0,1; 0,0,1,X-2,1,0; 0,0,0,1,X-2,0; 0,0,1,0,0,X-2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix_apply, cartanE6, Matrix.diagonal] <;> ring_nf

theorem cp : cartanE6.charpoly = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
  rw [Matrix.charpoly, charm, d6]
  ring

theorem rp : (cartanE6.map (Int.castRingHom ℝ)).charpoly =
        (X - C 1) * (X - C 3) *
          (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
          (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) := by
  rw [Matrix.charpoly_map, cp]
  set s : ℝ := √3 with hs
  set a : ℝ := √(2 + s) with ha
  set b : ℝ := √(2 - s) with hb
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : s < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have ha2 : a ^ 2 = 2 + s := Real.sq_sqrt (by linarith [Real.sqrt_nonneg 3])
  have hb2 : b ^ 2 = 2 - s := Real.sq_sqrt (by linarith)
  have hpa : (X - C (2 - a)) * (X - C (2 + a)) = X ^ 2 - C 4 * X + C (2 - s) := by
    have : (X - C (2 - a)) * (X - C (2 + a)) = X ^ 2 - C ((2 - a) + (2 + a)) * X + C ((2 - a) * (2 + a)) := by
      simp only [C_add, C_mul, C_sub]; ring
    rw [this]
    have h1 : (2 - a) + (2 + a) = 4 := by ring
    have h2 : (2 - a) * (2 + a) = 2 - s := by nlinarith [ha2]
    rw [h1, h2]
  have hpb : (X - C (2 - b)) * (X - C (2 + b)) = X ^ 2 - C 4 * X + C (2 + s) := by
    have : (X - C (2 - b)) * (X - C (2 + b)) = X ^ 2 - C ((2 - b) + (2 + b)) * X + C ((2 - b) * (2 + b)) := by
      simp only [C_add, C_mul, C_sub]; ring
    rw [this]
    have h1 : (2 - b) + (2 + b) = 4 := by ring
    have h2 : (2 - b) * (2 + b) = 2 + s := by nlinarith [hb2]
    rw [h1, h2]
  have hq : (X ^ 2 - C 4 * X + C (2 - s)) * (X ^ 2 - C 4 * X + C (2 + s)) =
      (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1 : ℝ[X]) := by
    have e1 : (C (2 - s) : ℝ[X]) + C (2 + s) = C 4 := by rw [← map_add]; congr 1; ring
    have e2 : (C (2 - s) : ℝ[X]) * C (2 + s) = 1 := by
      rw [← map_mul, ← map_one C]; congr 1; nlinarith [hs2]
    have e4 : (C 4 : ℝ[X]) = 4 := map_ofNat C 4
    have : (X ^ 2 - C 4 * X + C (2 - s)) * (X ^ 2 - C 4 * X + C (2 + s)) =
        (X ^ 2 - C 4 * X) ^ 2 + (X ^ 2 - C 4 * X) * (C (2 - s) + C (2 + s)) + C (2 - s) * C (2 + s) := by ring
    rw [this, e1, e2, e4]; ring
  have e1 : (C 1 : ℝ[X]) = 1 := map_one C
  have e3 : (C 3 : ℝ[X]) = 3 := map_ofNat C 3
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_ofNat]
  rw [e1, e3]
  calc _ = (X - 1) * (X - 3) * ((X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1 : ℝ[X])) := by
        simp
    _ = _ := by
        rw [← hq, ← hpa, ← hpb]; ring

end SON5

theorem OMA.solution : type_of% @OMA.S_mo_376639.main := ⟨SON5.cp, SON5.rp⟩
