import OMAStatements.S_mo_486673
import Mathlib

namespace Fab3

open Matrix OMA.S_mo_486673

lemma lap_psd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Laplacian A) : A.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · have h := hA.1
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact h
  · intro x
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
    have h2 : ∑ i, ∑ j, A i j * x i ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_mul, hA.2.2.2 i, zero_mul]
    have h3 : ∑ i, ∑ j, A i j * x j ^ 2 = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [← Finset.sum_mul]
      have : ∑ i, A i j = ∑ i, A j i := Finset.sum_congr rfl (fun i _ => hA.1.apply j i)
      rw [this, hA.2.2.2 j, zero_mul]
    have h4 : ∀ i j, x i * (A i j * x j) = (1 / 2) * (-A i j) * (x i - x j) ^ 2
        + (1 / 2) * (A i j * x i ^ 2) + (1 / 2) * (A i j * x j ^ 2) := by
      intros; ring
    have e : ∑ i, ∑ j, x i * (A i j * x j) = ∑ i, ∑ j, (1 / 2) * (-A i j) * (x i - x j) ^ 2 := by
      simp_rw [h4, Finset.sum_add_distrib, ← Finset.mul_sum, h2, h3]
      simp
    rw [e]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst hij; simp
    · have h5 := hA.2.2.1 i j hij
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)

open scoped MatrixOrder in
lemma exists_H {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Laplacian A) :
    ∃ H : Matrix (Fin n) (Fin n) ℝ, H.transpose * H = A := by
  have h0 : 0 ≤ A := (lap_psd A hA).nonneg
  refine ⟨CFC.sqrt A, ?_⟩
  have hs : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have ht : (CFC.sqrt A).transpose = CFC.sqrt A := by
    have := hs.1
    unfold Matrix.IsHermitian at this
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [ht]
  exact CFC.sqrt_mul_sqrt_self A h0

lemma backward {n : ℕ} (H Y B A : Matrix (Fin n) (Fin n) ℝ) (hA : H.transpose * H = A)
    (hQ : IsUnit (1 - H * Y * H.transpose).det) (hB : generate H Y = B) :
    (1 + B * A) * Y = B := by
  obtain ⟨R, hRdef⟩ : ∃ R, R = (1 - H * Y * H.transpose)⁻¹ := ⟨_, rfl⟩
  have hR : R * (1 - H * Y * H.transpose) = 1 := by rw [hRdef]; exact nonsing_inv_mul _ hQ
  obtain ⟨T, hT⟩ : ∃ T, T = H.transpose := ⟨_, rfl⟩
  rw [← hT] at hR hA
  have key : R * H * Y * T = R - 1 := by
    have h1 : R * (1 - H * Y * T) = R - R * H * Y * T := by noncomm_ring
    rw [h1] at hR
    have h2 := sub_eq_iff_eq_add.mp hR
    rw [eq_sub_iff_add_eq, add_comm]
    exact h2.symm
  rw [← hB, ← hA]
  unfold generate
  rw [← hRdef, ← hT]
  calc (1 + (Y + Y * T * R * H * Y) * (T * H)) * Y
      = Y + Y * T * H * Y + Y * T * (R * H * Y * T) * H * Y := by noncomm_ring
    _ = Y + Y * T * H * Y + Y * T * (R - 1) * H * Y := by rw [key]
    _ = Y + Y * T * R * H * Y := by noncomm_ring

lemma uniq {n : ℕ} (B A Y : Matrix (Fin n) (Fin n) ℝ) (hdet : IsUnit (1 + B * A).det)
    (h : (1 + B * A) * Y = B) : (1 + B * A)⁻¹ * B = Y := by
  calc (1 + B * A)⁻¹ * B = (1 + B * A)⁻¹ * ((1 + B * A) * Y) := by rw [h]
    _ = Y := nonsing_inv_mul_cancel_left _ _ hdet

/-- Woodbury-type facts for `M' = B - B T Pi H B`, with `P = 1 + H B T`, `Pi = P⁻¹`. -/
lemma forward_alg {n : ℕ} (H T B P Pi : Matrix (Fin n) (Fin n) ℝ)
    (hP : P = 1 + H * B * T) (h1 : P * Pi = 1) (h2 : Pi * P = 1) :
    (1 + B * (T * H)) * (B - B * T * Pi * H * B) = B ∧
    1 - H * (B - B * T * Pi * H * B) * T = Pi ∧
    (B - B * T * Pi * H * B) + (B - B * T * Pi * H * B) * T * P * H * (B - B * T * Pi * H * B)
      = B := by
  have hS : H * B * T = P - 1 := by rw [hP]; abel
  have k1 : H * B * T * Pi = 1 - Pi := by rw [hS, sub_mul, h1, one_mul]
  have k2 : Pi * (H * B * T) = 1 - Pi := by rw [hS, mul_sub, h2, mul_one]
  have a1 : (B - B * T * Pi * H * B) * T = B * T * Pi := by
    calc (B - B * T * Pi * H * B) * T = B * T - B * T * (Pi * (H * B * T)) := by noncomm_ring
      _ = B * T - B * T * (1 - Pi) := by rw [k2]
      _ = B * T * Pi := by noncomm_ring
  have a2 : H * (B - B * T * Pi * H * B) = Pi * H * B := by
    calc H * (B - B * T * Pi * H * B) = H * B - (H * B * T * Pi) * H * B := by noncomm_ring
      _ = H * B - (1 - Pi) * H * B := by rw [k1]
      _ = Pi * H * B := by noncomm_ring
  refine ⟨?_, ?_, ?_⟩
  · calc (1 + B * (T * H)) * (B - B * T * Pi * H * B)
        = B - B * T * Pi * H * B + B * T * H * B - B * T * (H * B * T * Pi) * H * B := by
          noncomm_ring
      _ = B - B * T * Pi * H * B + B * T * H * B - B * T * (1 - Pi) * H * B := by rw [k1]
      _ = B := by noncomm_ring
  · calc 1 - H * (B - B * T * Pi * H * B) * T = 1 - (H * (B - B * T * Pi * H * B)) * T := by
          noncomm_ring
      _ = 1 - Pi * H * B * T := by rw [a2]
      _ = 1 - Pi * (H * B * T) := by noncomm_ring
      _ = 1 - (1 - Pi) := by rw [k2]
      _ = Pi := by abel
  · calc (B - B * T * Pi * H * B) + (B - B * T * Pi * H * B) * T * P * H * (B - B * T * Pi * H * B)
        = (B - B * T * Pi * H * B) + ((B - B * T * Pi * H * B) * T) * P *
            (H * (B - B * T * Pi * H * B)) := by noncomm_ring
      _ = (B - B * T * Pi * H * B) + (B * T * Pi) * P * (Pi * H * B) := by rw [a1, a2]
      _ = (B - B * T * Pi * H * B) + B * T * (Pi * P) * Pi * H * B := by noncomm_ring
      _ = (B - B * T * Pi * H * B) + B * T * 1 * Pi * H * B := by rw [h2]
      _ = B := by noncomm_ring

end Fab3

open Matrix OMA.S_mo_486673 in
theorem OMA.solution : type_of% @OMA.S_mo_486673.main := by
  intro n A hA
  obtain ⟨H, hH⟩ := Fab3.exists_H A hA
  refine ⟨H, hH, ?_⟩
  intro m X B
  have hBdef : B = X.transpose * X := rfl
  clear_value B
  have hApsd := Fab3.lap_psd A hA
  -- P = 1 + H B Hᵀ is positive definite
  have hSpsd : (H * B * H.transpose).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (X * H.transpose)
    have e : (X * H.transpose).conjTranspose * (X * H.transpose) = H * B * H.transpose := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, hBdef]
      simp only [Matrix.mul_assoc]
    rwa [e] at h
  have hPpd : (1 + H * B * H.transpose).PosDef := PosDef.one.add_posSemidef hSpsd
  have hPdet : IsUnit (1 + H * B * H.transpose).det := isUnit_iff_ne_zero.mpr hPpd.det_pos.ne'
  have hdet : IsUnit (1 + B * A).det := by
    have e : (1 + B * A).det = (1 + H * B * H.transpose).det := by
      rw [← hH, ← Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc]
    rw [e]; exact hPdet
  constructor
  · intro hM
    obtain ⟨hw1, hw2, hw3⟩ := Fab3.forward_alg H H.transpose B (1 + H * B * H.transpose)
      (1 + H * B * H.transpose)⁻¹ rfl (mul_nonsing_inv _ hPdet) (nonsing_inv_mul _ hPdet)
    rw [hH] at hw1
    have hMeq := Fab3.uniq B A _ hdet hw1
    -- second formula for M, giving positive semidefiniteness
    have hXpsd : (X * A * X.transpose).PosSemidef := by
      have h := hApsd.conjTranspose_mul_mul_same X.transpose
      rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h
    have hP2pd : (1 + X * A * X.transpose).PosDef := PosDef.one.add_posSemidef hXpsd
    have hP2det : IsUnit (1 + X * A * X.transpose).det :=
      isUnit_iff_ne_zero.mpr hP2pd.det_pos.ne'
    have hM2 : (1 + B * A) * (X.transpose * (1 + X * A * X.transpose)⁻¹ * X) = B := by
      have e : (1 + B * A) * (X.transpose * (1 + X * A * X.transpose)⁻¹ * X)
          = X.transpose * ((1 + X * A * X.transpose) * (1 + X * A * X.transpose)⁻¹) * X := by
        rw [hBdef]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]
      rw [e, mul_nonsing_inv _ hP2det, Matrix.mul_one, hBdef]
    have hMeq2 := Fab3.uniq B A _ hdet hM2
    have hMpsd : ((1 + B * A)⁻¹ * B).PosSemidef := by
      rw [hMeq2]
      have h := hP2pd.inv.posSemidef.conjTranspose_mul_mul_same X
      rwa [conjTranspose_eq_transpose_of_trivial] at h
    refine ⟨(1 + B * A)⁻¹ * B, hMpsd, ?_, hM, ?_⟩
    · rw [hMeq, hw2]
      exact hPpd.inv
    · rw [hMeq]
      unfold generate
      rw [hw2, nonsing_inv_nonsing_inv _ hPdet]
      exact hw3
  · rintro ⟨Y, -, hQ, hdm, hgen⟩
    have hQdet : IsUnit (1 - H * Y * H.transpose).det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
    have h1 := Fab3.backward H Y B A hH hQdet hgen
    rw [Fab3.uniq B A Y hdet h1]
    exact hdm
