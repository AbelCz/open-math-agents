import OMAStatements.S_mo_38011
import Mathlib

open Matrix OMA.S_mo_38011

noncomputable def son18_J (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if j = Fin.rev i then 1 else 0

theorem son18_J_mul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (son18_J n * X) i j = X (Fin.rev i) j := by
  simp [son18_J, Matrix.mul_apply]

theorem son18_mul_J {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (X * son18_J n) i j = X i (Fin.rev j) := by
  simp only [son18_J, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp
  · intro b _ hb
    have : j ≠ Fin.rev b := by
      intro h; apply hb; rw [h]; simp
    simp [this]
  · simp

theorem son18_JJ (n : ℕ) : son18_J n * son18_J n = 1 := by
  ext i j
  rw [son18_J_mul]
  simp [son18_J, Matrix.one_apply, eq_comm]

theorem son18_J_transpose (n : ℕ) : (son18_J n)ᵀ = son18_J n := by
  ext i j
  simp only [son18_J, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : j = Fin.rev i
  · have : i = Fin.rev j := by rw [h]; simp
    rw [if_pos h, if_pos this]
  · have : ¬ i = Fin.rev j := by
      intro h'; apply h; rw [h']; simp
    rw [if_neg h, if_neg this]

theorem son18_J_star (n : ℕ) : star (son18_J n) = son18_J n := by
  ext i j
  have := congrFun (congrFun (son18_J_transpose n) i) j
  simp only [Matrix.transpose_apply] at this
  rw [Matrix.star_apply, this]
  simp only [son18_J, Matrix.of_apply]
  split_ifs <;> simp

theorem son18_lin (n : ℕ) (a b c d : ℂ) :
    (a • (1 : Matrix (Fin n) (Fin n) ℂ) + b • son18_J n) * (c • (1 : Matrix (Fin n) (Fin n) ℂ) + d • son18_J n) =
      (a * c + b * d) • (1 : Matrix (Fin n) (Fin n) ℂ) + (a * d + b * c) • son18_J n := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, son18_JJ]
  module

noncomputable def son18_P (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 - Complex.I) / 2) • (1 : Matrix (Fin n) (Fin n) ℂ) + ((1 + Complex.I) / 2) • son18_J n

theorem son18_PP (n : ℕ) : son18_P n * son18_P n = son18_J n := by
  unfold son18_P
  rw [son18_lin]
  have h1 : ((1 - Complex.I) / 2 * ((1 - Complex.I) / 2) + (1 + Complex.I) / 2 * ((1 + Complex.I) / 2)) = 0 := by
    ring_nf; simp [Complex.I_sq]
  have h2 : ((1 - Complex.I) / 2 * ((1 + Complex.I) / 2) + (1 + Complex.I) / 2 * ((1 - Complex.I) / 2)) = 1 := by
    ring_nf; simp [Complex.I_sq]; ring
  rw [h1, h2]; simp

theorem son18_P_transpose (n : ℕ) : (son18_P n)ᵀ = son18_P n := by
  unfold son18_P
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    son18_J_transpose]

theorem son18_PJ (n : ℕ) : son18_P n * son18_J n = son18_J n * son18_P n := by
  unfold son18_P
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem son18_PJP (n : ℕ) : son18_P n * son18_J n * son18_P n = 1 := by
  rw [son18_PJ, mul_assoc, son18_PP, son18_JJ]

theorem son18_PJP_l (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    son18_P n * (son18_J n * (son18_P n * X)) = X := by
  rw [← mul_assoc, ← mul_assoc, son18_PJP, one_mul]

theorem son18_JPP (n : ℕ) : son18_J n * son18_P n * son18_P n = 1 := by
  rw [mul_assoc, son18_PP, son18_JJ]

theorem son18_PJP' (n : ℕ) : son18_P n * (son18_J n * son18_P n) = 1 := by
  rw [← mul_assoc, son18_PJP]

theorem son18_G_of_O {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᵀ * A = 1) :
    (son18_P n * A * (son18_J n * son18_P n))ᵀ * son18_J n * (son18_P n * A * (son18_J n * son18_P n))
      = son18_J n := by
  simp only [Matrix.transpose_mul, son18_P_transpose, son18_J_transpose, mul_assoc]
  rw [son18_PJP_l, ← mul_assoc Aᵀ A, hA, one_mul, ← mul_assoc (son18_J n), son18_JJ, one_mul,
    son18_PP]

theorem son18_JJ_l (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    son18_J n * (son18_J n * X) = X := by
  rw [← mul_assoc, son18_JJ, one_mul]

theorem son18_O_of_G {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ)
    (hg : gᵀ * son18_J n * g = son18_J n) :
    (son18_J n * son18_P n * g * son18_P n)ᵀ * (son18_J n * son18_P n * g * son18_P n) = 1 := by
  simp only [Matrix.transpose_mul, son18_P_transpose, son18_J_transpose, mul_assoc]
  rw [son18_JJ_l, ← mul_assoc (son18_P n) (son18_P n), son18_PP]
  have key : gᵀ * (son18_J n * (g * son18_P n)) = son18_J n * son18_P n := by
    rw [← mul_assoc, ← mul_assoc, hg]
  rw [key, son18_PJP']

theorem son18_round {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    son18_P n * (son18_J n * son18_P n * g * son18_P n) * (son18_J n * son18_P n) = g := by
  simp only [mul_assoc]
  rw [son18_PJP_l, son18_PJP', mul_one]

theorem son18_JPP_l {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    son18_J n * (son18_P n * (son18_P n * X)) = X := by
  rw [← mul_assoc, ← mul_assoc, son18_JPP, one_mul]

theorem son18_round' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    son18_J n * son18_P n * (son18_P n * A * (son18_J n * son18_P n)) * son18_P n = A := by
  simp only [mul_assoc]
  rw [son18_JPP_l, son18_PP, son18_JJ, mul_one]

theorem son18_upr_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} (hA : IsUpperPosReal m A)
    (hB : IsUpperPosReal m B) : IsUpperPosReal m (A * B) := by
  refine ⟨?_, ?_⟩
  · intro i j hji
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < i
    · rw [hA.1 i k hk, zero_mul]
    · rw [hB.1 k j (lt_of_lt_of_le hji (not_lt.mp hk)), mul_zero]
  · intro i
    obtain ⟨a, ha, hai⟩ := hA.2 i
    obtain ⟨b, hb, hbi⟩ := hB.2 i
    refine ⟨a * b, mul_pos ha hb, ?_⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hai, hbi]; push_cast; ring
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h | h
      · rw [hA.1 i k h, zero_mul]
      · rw [hB.1 k i h, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem son18_upr_det {m : ℕ} {R : Matrix (Fin m) (Fin m) ℂ} (h : IsUpperPosReal m R) :
    R.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j hij => h.1 i j hij)]
  refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
  obtain ⟨r, hr, hri⟩ := h.2 i
  rw [hri]; exact_mod_cast hr.ne'

theorem son18_upr_inv {m : ℕ} {R : Matrix (Fin m) (Fin m) ℂ} (h : IsUpperPosReal m R) :
    IsUpperPosReal m R⁻¹ ∧ ∀ i, R⁻¹ i i * R i i = 1 := by
  have hd : IsUnit R.det := (isUnit_iff_ne_zero).mpr (son18_upr_det h)
  haveI : Invertible R := Matrix.invertibleOfIsUnitDet R hd
  have hR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hd
  have hup : ∀ i j, j < i → R⁻¹ i j = 0 := fun i j hji =>
    Matrix.blockTriangular_inv_of_blockTriangular (M := R) (fun i j hij => h.1 i j hij) hji
  have hdiag : ∀ i, R⁻¹ i i * R i i = 1 := by
    intro i
    have := congrFun (congrFun hR i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at this
    · simpa using this
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hk | hk
      · rw [hup i k hk, zero_mul]
      · rw [h.1 k i hk, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  refine ⟨⟨hup, fun i => ?_⟩, hdiag⟩
  obtain ⟨r, hr, hri⟩ := h.2 i
  refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
  have := hdiag i
  rw [hri] at this
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp
  linear_combination this

theorem son18_upr_unitary {m : ℕ} {V : Matrix (Fin m) (Fin m) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin m) ℂ) (h : IsUpperPosReal m V) : V = 1 := by
  have hinv : V⁻¹ = star V := by
    apply Matrix.inv_eq_right_inv
    exact (Matrix.mem_unitaryGroup_iff.mp hV)
  obtain ⟨hup, hdiag⟩ := son18_upr_inv h
  rw [hinv] at hup hdiag
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := hup.1 j i hij
    simp only [Matrix.star_apply] at this
    have h0 : V i j = 0 := by simpa using this
    simp [h0, Matrix.one_apply_ne hij.ne]
  · obtain ⟨r, hr, hri⟩ := h.2 i
    have := hdiag i
    simp only [Matrix.star_apply, hri] at this
    simp only [Matrix.one_apply_eq, hri]
    have h1 : (r : ℂ) * r = 1 := by simpa using this
    have h2 : r * r = 1 := by exact_mod_cast h1
    have : r = 1 := by nlinarith
    rw [this]; simp
  · rw [h.1 i j hji, Matrix.one_apply_ne hji.ne']

theorem son18_J_mem (n : ℕ) : son18_J n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, son18_J_star, son18_JJ]

theorem son18_transpose_mem {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) : Uᵀ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : star (Uᵀ) = (star U)ᵀ := by ext i j; simp [Matrix.star_apply]
  rw [h1, ← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff'.mp hU]
  simp

theorem son18_upr_tau {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : IsUpperPosReal n A) :
    IsUpperPosReal n (son18_J n * (Aᵀ * son18_J n)) := by
  refine ⟨?_, ?_⟩
  · intro i j hji
    rw [son18_J_mul, son18_mul_J, Matrix.transpose_apply]
    exact h.1 _ _ (Fin.rev_lt_rev.mpr hji)
  · intro i
    obtain ⟨r, hr, hri⟩ := h.2 (Fin.rev i)
    exact ⟨r, hr, by rw [son18_J_mul, son18_mul_J, Matrix.transpose_apply, hri]⟩

theorem son18_invariant {n : ℕ} {U R : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hR : IsUpperPosReal n R)
    (hg : (U * R)ᵀ * son18_J n * (U * R) = son18_J n) :
    Uᵀ * son18_J n * U = son18_J n ∧ Rᵀ * son18_J n * R = son18_J n := by
  set M : Matrix (Fin n) (Fin n) ℂ := Uᵀ * son18_J n * U with hM
  have hMR : Rᵀ * M * R = son18_J n := by
    rw [← hg, hM]; simp only [Matrix.transpose_mul, mul_assoc]
  have hMu : M ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (son18_transpose_mem hU) (son18_J_mem n)) hU
  obtain ⟨hRi, -⟩ := son18_upr_inv hR
  have hd : IsUnit R.det := (isUnit_iff_ne_zero).mpr (son18_upr_det hR)
  have hRRi : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hd
  have hRiR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hd
  have hMeq : M = (R⁻¹)ᵀ * son18_J n * R⁻¹ := by
    have h1 : (R⁻¹)ᵀ * (Rᵀ * M * R) * R⁻¹ = M := by
      have e1 : (R⁻¹)ᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, hRRi]; simp
      calc (R⁻¹)ᵀ * (Rᵀ * M * R) * R⁻¹ = ((R⁻¹)ᵀ * Rᵀ) * M * (R * R⁻¹) := by
            simp only [mul_assoc]
        _ = M := by rw [e1, hRRi]; simp
    rw [← h1, hMR]
  have hJM : IsUpperPosReal n (son18_J n * M) := by
    rw [hMeq]
    have : son18_J n * ((R⁻¹)ᵀ * son18_J n * R⁻¹) =
        (son18_J n * ((R⁻¹)ᵀ * son18_J n)) * R⁻¹ := by simp only [mul_assoc]
    rw [this]
    exact son18_upr_mul (son18_upr_tau hRi) hRi
  have hJMu : son18_J n * M ∈ Matrix.unitaryGroup (Fin n) ℂ := Submonoid.mul_mem _ (son18_J_mem n) hMu
  have h1 : son18_J n * M = 1 := son18_upr_unitary hJMu hJM
  have hMJ : M = son18_J n := by
    have := congrArg (fun X => son18_J n * X) h1
    simpa [← mul_assoc, son18_JJ] using this
  refine ⟨hMJ, ?_⟩
  rw [hMJ] at hMR
  exact hMR

theorem son18_gs_diag {n : ℕ} (f : Fin n → EuclideanSpace ℂ (Fin n))
    (hli : LinearIndependent ℂ f) (i : Fin n) :
    inner ℂ (InnerProductSpace.gramSchmidtNormed ℂ f i) (f i) =
      ((‖InnerProductSpace.gramSchmidt ℂ f i‖ : ℝ) : ℂ) := by
  have hne : InnerProductSpace.gramSchmidt ℂ f i ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero i hli
  have hn : (0 : ℝ) < ‖InnerProductSpace.gramSchmidt ℂ f i‖ := norm_pos_iff.mpr hne
  have hdec := InnerProductSpace.gramSchmidt_def'' ℂ f i
  have h1 : inner ℂ (InnerProductSpace.gramSchmidt ℂ f i) (f i) =
      ((‖InnerProductSpace.gramSchmidt ℂ f i‖ : ℝ) : ℂ) ^ 2 := by
    calc inner ℂ (InnerProductSpace.gramSchmidt ℂ f i) (f i)
        = inner ℂ (InnerProductSpace.gramSchmidt ℂ f i) (InnerProductSpace.gramSchmidt ℂ f i +
          ∑ j ∈ Finset.Iio i, (inner ℂ (InnerProductSpace.gramSchmidt ℂ f j) (f i) /
            ((‖InnerProductSpace.gramSchmidt ℂ f j‖ : ℝ) : ℂ) ^ 2) •
            InnerProductSpace.gramSchmidt ℂ f j) := congrArg _ hdec
      _ = _ := by
        rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, inner_self_eq_norm_sq_to_K]
        · simp
        · intro j hj
          have hji : j ≠ i := (Finset.mem_Iio.mp hj).ne
          rw [inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℂ f hji.symm, mul_zero]
  have h2 : InnerProductSpace.gramSchmidtNormed ℂ f i =
      ((‖InnerProductSpace.gramSchmidt ℂ f i‖⁻¹ : ℝ) : ℂ) • InnerProductSpace.gramSchmidt ℂ f i := by
    simp [InnerProductSpace.gramSchmidtNormed]
  rw [h2, inner_smul_left, h1]
  have hn' : ((‖InnerProductSpace.gramSchmidt ℂ f i‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Complex.conj_ofReal]
  push_cast
  field_simp

theorem son18_qr {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (hg : IsUnit g.det) :
    ∃ U R : Matrix (Fin n) (Fin n) ℂ, U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      IsUpperPosReal n R ∧ g = U * R := by
  classical
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun j => WithLp.toLp 2 (fun i => g i j)
  have hli : LinearIndependent ℂ f := by
    have h0 : LinearIndependent ℂ (fun j => g.col j) :=
      Matrix.linearIndependent_cols_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det g).mpr hg)
    exact h0.map' (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap
      (LinearEquiv.ker _)
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hcard f
  let a : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) := EuclideanSpace.basisFun (Fin n) ℂ
  refine ⟨a.toBasis.toMatrix b, b.toBasis.toMatrix f, a.toMatrix_orthonormalBasis_mem_unitary b,
    ⟨?_, ?_⟩, ?_⟩
  · exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular hcard f
  · intro i
    have hb : b i = InnerProductSpace.gramSchmidtNormed ℂ f i := by
      apply InnerProductSpace.gramSchmidtOrthonormalBasis_apply hcard
      intro h0
      have := InnerProductSpace.gramSchmidtNormed_unit_length i hli
      rw [h0] at this; simp at this
    have hne : InnerProductSpace.gramSchmidt ℂ f i ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero i hli
    refine ⟨‖InnerProductSpace.gramSchmidt ℂ f i‖, norm_pos_iff.mpr hne, ?_⟩
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, hb]
    exact son18_gs_diag f hli i
  · have key := Module.Basis.toMatrix_mul_toMatrix (b := a.toBasis) (b' := b.toBasis) f
    rw [OrthonormalBasis.coe_toBasis] at key
    rw [key]
    ext i j
    simp [Module.Basis.toMatrix_apply, a, f]

theorem son18_qr_unique {n : ℕ} {U1 U2 R1 R2 : Matrix (Fin n) (Fin n) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hR1 : IsUpperPosReal n R1) (hR2 : IsUpperPosReal n R2) (h : U1 * R1 = U2 * R2) :
    U1 = U2 ∧ R1 = R2 := by
  have hs : star U2 ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hU2
  have hV : star U2 * U1 ∈ Matrix.unitaryGroup (Fin n) ℂ := Submonoid.mul_mem _ hs hU1
  have hVR : (star U2 * U1) * R1 = R2 := by
    rw [mul_assoc, h, ← mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hU2, one_mul]
  obtain ⟨hRi, -⟩ := son18_upr_inv hR1
  have hd : IsUnit R1.det := (isUnit_iff_ne_zero).mpr (son18_upr_det hR1)
  have hRRi : R1 * R1⁻¹ = 1 := Matrix.mul_nonsing_inv R1 hd
  have hV' : star U2 * U1 = R2 * R1⁻¹ := by
    rw [← hVR, mul_assoc, hRRi, mul_one]
  have hV1 : star U2 * U1 = 1 := by
    apply son18_upr_unitary hV
    rw [hV']
    exact son18_upr_mul hR2 hRi
  refine ⟨?_, ?_⟩
  · have := congrArg (fun X => U2 * X) hV1
    simpa [← mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU2] using this
  · rw [hV1, one_mul] at hVR; exact hVR

noncomputable def son18_Pu (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) ℂ :=
  ⟨son18_P n, son18_J n * son18_P n, son18_PJP' n, son18_JPP n⟩

noncomputable def son18_phi (n : ℕ) :
    ComplexOrthogonalGroup n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  (MulAut.conj (son18_Pu n)).toMonoidHom.comp (Subgroup.subtype _)

theorem son18_phi_val {n : ℕ} (g : ComplexOrthogonalGroup n) :
    ((son18_phi n g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      son18_P n * ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (son18_J n * son18_P n) := by
  rfl

theorem son18_phi_inj (n : ℕ) : Function.Injective (son18_phi n) := by
  intro g h hgh
  have h1 := congrArg (fun x : Matrix.GeneralLinearGroup (Fin n) ℂ => (x : Matrix (Fin n) (Fin n) ℂ)) hgh
  simp only [son18_phi_val] at h1
  have h2 : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      ((h : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← son18_round' ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ),
      ← son18_round' ((h : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ), h1]
  exact Subtype.ext (Units.ext h2)

theorem son18_phi_cont (n : ℕ) :
    Continuous (fun g : ComplexOrthogonalGroup n =>
      ((son18_phi n g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) := by
  simp only [son18_phi_val]
  have : Continuous (fun g : ComplexOrthogonalGroup n =>
      ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) :=
    Units.continuous_val.comp continuous_subtype_val
  fun_prop

theorem son18_mkO {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᵀ * A = 1) :
    ∃ u : ComplexOrthogonalGroup n,
      ((u : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = A := by
  have h2 : A * Aᵀ = 1 := mul_eq_one_comm.mp hA
  exact ⟨⟨⟨A, Aᵀ, h2, hA⟩, hA⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_38011.main := by
  intro n
  have hG : ∀ g : ComplexOrthogonalGroup n,
      (((son18_phi n g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))ᵀ *
        son18_J n * ((son18_phi n g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        = son18_J n := by
    intro g
    rw [son18_phi_val]
    exact son18_G_of_O _ g.2
  refine ⟨n, son18_phi n, son18_phi_inj n, son18_phi_cont n, ?_, ?_⟩
  · intro g
    have hu : IsUnit ((son18_phi n g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)
    obtain ⟨U, R, hU, hR, hUR⟩ := son18_qr _ hu
    refine ⟨(U, R), ⟨hU, hR, hUR⟩, ?_⟩
    rintro ⟨U', R'⟩ ⟨hU', hR', hUR'⟩
    have := son18_qr_unique hU' hU hR' hR (hUR'.symm.trans hUR)
    exact Prod.ext this.1 this.2
  · intro g U R hU hR h
    have hg := hG g
    rw [h] at hg
    obtain ⟨h1, h2⟩ := son18_invariant hU hR hg
    constructor
    · obtain ⟨u, hu⟩ := son18_mkO _ (son18_O_of_G U h1)
      refine ⟨u, ?_⟩
      rw [son18_phi_val, hu]
      exact son18_round U
    · obtain ⟨u, hu⟩ := son18_mkO _ (son18_O_of_G R h2)
      refine ⟨u, ?_⟩
      rw [son18_phi_val, hu]
      exact son18_round R
