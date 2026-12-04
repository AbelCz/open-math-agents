import OMAStatements.S_arxiv_2203_05404

namespace OMA.Aux2203

variable {r : ℕ}

theorem L1 (a : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) (hy : IsUnit y.det) :
    1 + a • (x * y) = (y⁻¹ + a • x) * y := by
  rw [add_mul, Matrix.nonsing_inv_mul _ hy, Matrix.smul_mul]

theorem L2 (a : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) (hy : IsUnit y.det) :
    1 + a • (y * x) = y * (y⁻¹ + a • x) := by
  rw [mul_add, Matrix.mul_nonsing_inv _ hy, Matrix.mul_smul]

theorem udet {M : Matrix (Fin r) (Fin r) ℝ} (h : M.PosDef) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit

theorem Ppd {a : ℝ} (ha : 0 < a) {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef)
    (hy : y.PosDef) : (y⁻¹ + a • x).PosDef := hy.inv.add (hx.smul ha)

/-- first normal form -/
theorem G1 (a b : ℝ) (ha : 0 < a) (x y : Matrix (Fin r) (Fin r) ℝ) (hx : x.PosDef)
    (hy : y.PosDef) :
    y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y)) = (y⁻¹ + a • x)⁻¹ * ((y⁻¹ + b • x) * y) := by
  rw [L1 a x y (udet hy), L1 b x y (udet hy), Matrix.mul_inv_rev, ← Matrix.mul_assoc y,
    Matrix.mul_nonsing_inv _ (udet hy), Matrix.one_mul]

/-- second normal form -/
theorem G2 (a b : ℝ) (hb : 0 < b) (x y : Matrix (Fin r) (Fin r) ℝ) (hx : x.PosDef)
    (hy : y.PosDef) :
    x * (1 + b • (y * x))⁻¹ * (1 + a • (y * x)) = x * ((y⁻¹ + b • x)⁻¹ * (y⁻¹ + a • x)) := by
  rw [L2 a x y (udet hy), L2 b x y (udet hy), Matrix.mul_inv_rev, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (udet hy)]

theorem Gpd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (x y : Matrix (Fin r) (Fin r) ℝ) (hx : x.PosDef) (hy : y.PosDef) :
    (y * (1 + a • (x * y))⁻¹ * (1 + b • (x * y))).PosDef := by
  rw [G1 a b ha x y hx hy]
  have hPa := Ppd ha hx hy
  have hPb := Ppd hb hx hy
  have hyu := udet hy
  rcases lt_or_gt_of_ne hab with h | h
  · -- a < b : inverse is PD
    set H : Matrix (Fin r) (Fin r) ℝ := (a / b) • y⁻¹ + (1 - a / b) • (y⁻¹ * (y⁻¹ + b • x)⁻¹ * y⁻¹)
      with hH
    have hHpd : H.PosDef := by
      apply Matrix.PosDef.add
      · exact hy.inv.smul (div_pos ha hb)
      · refine Matrix.PosDef.smul ?_ (sub_pos.mpr ((div_lt_one hb).mpr h))
        have := hPb.inv.conjTranspose_mul_mul_same (B := y⁻¹)
          (Matrix.mulVec_injective_of_isUnit hy.inv.isUnit)
        rwa [hy.inv.isHermitian.eq] at this
    have hH2 : H = y⁻¹ * ((y⁻¹ + b • x)⁻¹ * (y⁻¹ + a • x)) := by
      have e : y⁻¹ + a • x = (a / b) • (y⁻¹ + b • x) + (1 - a / b) • y⁻¹ := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ hb.ne', sub_smul, one_smul]; abel
      rw [e, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.nonsing_inv_mul _ (udet hPb), Matrix.mul_one, hH,
        Matrix.mul_assoc]
    have hinv : H⁻¹ = (y⁻¹ + a • x)⁻¹ * ((y⁻¹ + b • x) * y) := by
      apply Matrix.inv_eq_right_inv
      rw [hH2]
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ (udet hPa),
        Matrix.nonsing_inv_mul_cancel_left _ _ (udet hPb), Matrix.nonsing_inv_mul _ hyu]
    rw [← hinv]
    exact hHpd.inv
  · -- b < a
    have e : y⁻¹ + b • x = (b / a) • (y⁻¹ + a • x) + (1 - b / a) • y⁻¹ := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ ha.ne', sub_smul, one_smul]; abel
    have e2 : (y⁻¹ + a • x)⁻¹ * ((y⁻¹ + b • x) * y) =
        (b / a) • y + (1 - b / a) • (y⁻¹ + a • x)⁻¹ := by
      rw [e, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hyu,
        mul_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.nonsing_inv_mul_cancel_left _ _ (udet hPa), Matrix.mul_one]
    rw [e2]
    apply Matrix.PosDef.add
    · exact hy.smul (div_pos hb ha)
    · exact hPa.inv.smul (sub_pos.mpr ((div_lt_one ha).mpr h))

end OMA.Aux2203

open OMA.Aux2203 OMA.S_arxiv_2203_05404 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05404.main := by
  intro r α β hα hβ hαβ x y hx hy
  have hu : (F r α β x y).1.PosDef := Gpd α β hα hβ hαβ x y hx hy
  have hv : (F r α β x y).2.PosDef := Gpd β α hβ hα (Ne.symm hαβ) y x hy hx
  refine ⟨hu, hv, ?_⟩
  have hPa := udet (Ppd hα hx hy)
  have hPb := udet (Ppd hβ hx hy)
  have hyu := udet hy
  have c1 : ∀ c : ℝ, (y⁻¹ + c • x) * (y * x) = (x * y) * (y⁻¹ + c • x) := by
    intro c
    rw [add_mul, mul_add, Matrix.nonsing_inv_mul_cancel_left _ _ hyu, Matrix.mul_assoc x,
      Matrix.mul_nonsing_inv _ hyu, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have eu : (F r α β x y).1 = (y⁻¹ + α • x)⁻¹ * ((y⁻¹ + β • x) * y) := G1 α β hα x y hx hy
  have ev : (F r α β x y).2 = x * ((y⁻¹ + β • x)⁻¹ * (y⁻¹ + α • x)) := G2 α β hβ x y hx hy
  have hvu : (F r α β x y).2 * (F r α β x y).1 = x * y := by
    rw [eu, ev]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hPa, Matrix.nonsing_inv_mul_cancel_left _ _ hPb]
  have huv : (F r α β x y).1 * (F r α β x y).2 = y * x := by
    rw [eu, ev]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc y x, ← Matrix.mul_assoc (y⁻¹ + β • x) (y * x), c1 β]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hPb, ← Matrix.mul_assoc x y, ← c1 α,
      Matrix.nonsing_inv_mul_cancel_left _ _ hPa]
  ext : 1
  · show (F r α β x y).2 * (1 + α • ((F r α β x y).1 * (F r α β x y).2))⁻¹ *
      (1 + β • ((F r α β x y).1 * (F r α β x y).2)) = x
    rw [huv, ev, L2 α x y hyu, L2 β x y hyu, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hPa, Matrix.nonsing_inv_mul_cancel_left _ _ hyu,
      Matrix.nonsing_inv_mul _ hPb, Matrix.mul_one]
  · show (F r α β x y).1 * (1 + β • ((F r α β x y).2 * (F r α β x y).1))⁻¹ *
      (1 + α • ((F r α β x y).2 * (F r α β x y).1)) = y
    rw [hvu, eu, L1 α x y hyu, L1 β x y hyu, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hyu, Matrix.mul_nonsing_inv_cancel_left _ _ hPb,
      Matrix.nonsing_inv_mul_cancel_left _ _ hPa]
