import OMAStatements.S_mo_63555
import Mathlib

open Matrix Finset

theorem OMA.rec_exists (n : ℕ) (z d : Fin n → ℝ) :
    ∃ c : Fin n → ℝ, ∀ i, c i = z i * (1 - ∑ k ∈ Iio i, c k ^ 2) / d i := by
  have h : ∀ N : ℕ, ∃ c : Fin n → ℝ, ∀ i : Fin n, i.val < N →
      c i = z i * (1 - ∑ k ∈ Iio i, c k ^ 2) / d i := by
    intro N
    induction N with
    | zero => exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨c, hc⟩ := ih
      by_cases hN : N < n
      · refine ⟨Function.update c ⟨N, hN⟩ (z ⟨N, hN⟩ * (1 - ∑ k ∈ Iio ⟨N, hN⟩, c k ^ 2) / d ⟨N, hN⟩),
          fun i hi => ?_⟩
        have hsum : ∀ i : Fin n, i.val ≤ N →
            ∑ k ∈ Iio i, Function.update c ⟨N, hN⟩
              (z ⟨N, hN⟩ * (1 - ∑ k ∈ Iio ⟨N, hN⟩, c k ^ 2) / d ⟨N, hN⟩) k ^ 2
            = ∑ k ∈ Iio i, c k ^ 2 := by
          intro i hi
          apply Finset.sum_congr rfl
          intro k hk
          have hk' : k.val < i.val := Fin.lt_def.1 (Finset.mem_Iio.1 hk)
          rw [Function.update_of_ne]
          intro hkk
          rw [hkk] at hk'
          simp at hk'
          omega
        rw [hsum i (by omega)]
        by_cases hiN : i = ⟨N, hN⟩
        · subst hiN
          rw [Function.update_self]
        · rw [Function.update_of_ne hiN]
          apply hc
          have : i.val ≠ N := fun h => hiN (Fin.ext h)
          omega
      · exact ⟨c, fun i _ => hc i (by omega)⟩
  obtain ⟨c, hc⟩ := h n
  exact ⟨c, fun i => hc i i.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_63555.main := by
  intro n L J D v hL hJ hLpos hJpos hEq z d S
  have hLdet : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact (Finset.prod_pos fun i _ => hLpos i).ne'.isUnit
  have hJdet : IsUnit J.det := by
    rw [Matrix.det_of_isLowerTriangular J hJ]
    exact (Finset.prod_pos fun i _ => hJpos i).ne'.isUnit
  letI : Invertible J := Matrix.invertibleOfIsUnitDet J hJdet
  have hJinv : (J⁻¹).BlockTriangular (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ) :=
    Matrix.blockTriangular_inv_of_blockTriangular hJ
  set W := J⁻¹ * L with hW
  have hWl : W.BlockTriangular (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ) := hJinv.mul hL
  have hJW : J * W = L := by rw [hW, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJdet, Matrix.one_mul]
  have hW0 : ∀ i j : Fin n, i < j → W i j = 0 := fun i j hij => hWl (OrderDual.toDual_lt_toDual.2 hij)
  have hJ0 : ∀ i j : Fin n, i < j → J i j = 0 := fun i j hij => hJ (OrderDual.toDual_lt_toDual.2 hij)
  have hWd : ∀ i, W i i = d i := by
    intro i
    have h1 : L i i = J i i * W i i := by
      rw [← hJW, Matrix.mul_apply]
      apply Finset.sum_eq_single i
      · intro k _ hk
        rcases lt_or_gt_of_ne hk with h | h
        · rw [hW0 k i h, mul_zero]
        · rw [hJ0 i k h, zero_mul]
      · intro h; exact absurd (mem_univ i) h
    show W i i = L i i / J i i
    rw [h1, mul_div_cancel_left₀ _ (hJpos i).ne']
  have hWW : W * Wᵀ = 1 + vecMulVec z z := by
    rw [hW, transpose_mul]
    calc J⁻¹ * L * (Lᵀ * J⁻¹ᵀ) = J⁻¹ * (L * Lᵀ) * J⁻¹ᵀ := by simp only [Matrix.mul_assoc]
      _ = J⁻¹ * J * (Jᵀ * J⁻¹ᵀ) + J⁻¹ * vecMulVec v v * J⁻¹ᵀ := by
        rw [hEq, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = 1 + vecMulVec z z := by
        rw [Matrix.nonsing_inv_mul J hJdet, ← transpose_mul, Matrix.nonsing_inv_mul J hJdet,
          transpose_one, Matrix.one_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
          Matrix.vecMul_transpose]
  obtain ⟨c, hc⟩ := OMA.rec_exists n z d
  have hdpos : ∀ i, 0 < d i := fun i => div_pos (hLpos i) (hJpos i)
  have key : ∀ N : ℕ, ∀ j : Fin n, j.val < N → ∀ i, j < i → W i j = z i * c j := by
    intro N
    induction N with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ N ih =>
      intro j hj i hji
      have e1 : (W * Wᵀ) i j = z i * z j := by
        rw [hWW, Matrix.add_apply, Matrix.one_apply_ne hji.ne', zero_add, vecMulVec_apply]
      rw [Matrix.mul_apply] at e1
      have e2 : ∑ k, W i k * Wᵀ k j = ∑ k ∈ Iic j, W i k * W j k := by
        symm
        simp only [transpose_apply]
        apply Finset.sum_subset (subset_univ _)
        intro k _ hk
        rw [mem_Iic, not_le] at hk
        rw [hW0 j k hk, mul_zero]
      rw [e2, ← Finset.Iio_insert, Finset.sum_insert (by simp), hWd j] at e1
      have e3 : ∑ k ∈ Iio j, W i k * W j k = z i * z j * ∑ k ∈ Iio j, c k ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hkj : k < j := mem_Iio.1 hk
        have hkN : k.val < N := by have : k.val < j.val := hkj; omega
        rw [ih k hkN i (hkj.trans hji), ih k hkN j hkj]
        ring
      rw [e3] at e1
      rw [hc j]
      have hd := (hdpos j).ne'
      field_simp
      linarith
  have key' : ∀ i j : Fin n, j < i → W i j = z i * c j := fun i j h => key (j.val + 1) j (by omega) i h
  have hWT : ∀ M : Matrix (Fin n) (Fin n) ℝ, OMA.S_mo_63555.applyUpdate d z c M = W * M := by
    intro M
    ext i j
    rw [Matrix.mul_apply]
    have e2 : ∑ k, W i k * M k j = ∑ k ∈ Iic i, W i k * M k j := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro k _ hk
      rw [mem_Iic, not_le] at hk
      rw [hW0 i k hk, zero_mul]
    rw [e2, ← Finset.Iio_insert, Finset.sum_insert (by simp), hWd i]
    show d i * M i j + z i * ∑ k ∈ Iio i, c k * M k j = _
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [key' i k (mem_Iio.1 hk)]
    ring
  refine ⟨c, hc, ?_⟩
  rw [hWT, hWT]
  have hJi : J⁻¹ = W * L⁻¹ := by
    rw [hW, Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLdet, Matrix.mul_one]
  show J⁻¹ * D * J⁻¹ᵀ = (W * (W * (L⁻¹ * D * L⁻¹ᵀ))ᵀ)ᵀ
  rw [hJi]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
