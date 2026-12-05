import OMAStatements.S_mo_121477
import Mathlib

open Matrix MeasureTheory OMA.S_mo_121477
open scoped Matrix MatrixOrder

lemma qf (A H : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (Aᵀ * H * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ H *ᵥ (A *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]

lemma sqrtH (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℝ, Rᵀ = R ∧ R * R = H ∧ R.det = Real.sqrt H.det := by
  have hs := hH.posSemidef
  have h0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hs
  have hR : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ CFC.sqrt H := CFC.sqrt_nonneg H
  have hR' := Matrix.nonneg_iff_posSemidef.mp hR
  refine ⟨CFC.sqrt H, ?_, ?_, ?_⟩
  · have := hR'.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  · have := CFC.sq_sqrt H h0
    rwa [sq] at this
  · have := Matrix.PosSemidef.det_sqrt hs
    simpa using this

lemma ell_eq (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R.det = Real.sqrt H.det ∧ ellipse H = (R.mulVec) ⁻¹' ellipse 1 := by
  obtain ⟨R, hT, hRR, hd⟩ := sqrtH H hH
  refine ⟨R, hd, ?_⟩
  ext x
  have : x ⬝ᵥ (H *ᵥ x) = (R *ᵥ x) ⬝ᵥ (1 *ᵥ (R *ᵥ x)) := by
    have := qf R 1 x
    rw [hT, Matrix.mul_one, hRR] at this
    exact this
  simp only [ellipse, Set.mem_setOf_eq, Set.mem_preimage, this]

theorem sol_aux :
    ∀ (H : Matrix (Fin 2) (Fin 2) ℝ), H.PosDef →
      (∀ (A : Matrix (Fin 2) (Fin 2) ℝ),
        (A.mulVec '' ellipse 1 ⊆ ellipse H) ↔ (1 - Aᵀ * H * A).PosSemidef) ∧
      volume (ellipse H) =
        ENNReal.ofReal ((Real.sqrt H.det)⁻¹) * volume (ellipse 1) := by
  intro H hH
  refine ⟨fun A => ?_, ?_⟩
  · have hq : ∀ x : Fin 2 → ℝ, x ⬝ᵥ (1 - Aᵀ * H * A) *ᵥ x = x ⬝ᵥ x - (A *ᵥ x) ⬝ᵥ H *ᵥ (A *ᵥ x) := by
      intro x
      rw [Matrix.sub_mulVec, dotProduct_sub, qf, Matrix.one_mulVec]
    have hherm : (1 - Aᵀ * H * A).IsHermitian := by
      have := hH.isHermitian
      rw [Matrix.IsHermitian] at this ⊢
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at this ⊢
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul, this,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · intro h
      refine ⟨hherm, fun x => ?_⟩
      simp only [star_trivial]
      rw [hq]
      by_cases hx : x ⬝ᵥ x = 0
      · have hx0 : x = 0 := (dotProduct_self_eq_zero).mp hx
        subst hx0; simp
      · have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dotProduct_self_star_nonneg x |>.trans_eq' (by simp)) (Ne.symm hx)
        set c := x ⬝ᵥ x with hc
        have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hpos
        have hmem : (Real.sqrt c)⁻¹ • x ∈ ellipse 1 := by
          simp only [ellipse, Set.mem_setOf_eq, Matrix.one_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hx]
        have := h ⟨_, hmem, rfl⟩
        simp only [ellipse, Set.mem_setOf_eq, Matrix.one_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
        have e : (Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * ((A *ᵥ x) ⬝ᵥ H *ᵥ (A *ᵥ x))) = (A *ᵥ x) ⬝ᵥ H *ᵥ (A *ᵥ x) / c := by
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le]; ring
        rw [e, div_le_one hpos] at this
        linarith
    · rintro ⟨-, h⟩ y ⟨x, hx, rfl⟩
      have := h x
      simp only [star_trivial] at this
      rw [hq] at this
      simp only [ellipse, Set.mem_setOf_eq, Matrix.one_mulVec] at hx ⊢
      linarith
  · obtain ⟨R, hd, he⟩ := ell_eq H hH
    have hdpos : 0 < H.det := hH.det_pos
    have hRne : LinearMap.det (Matrix.toLin' R) ≠ 0 := by
      rw [LinearMap.det_toLin', hd]; exact (Real.sqrt_pos.mpr hdpos).ne'
    rw [he]
    have := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 2 → ℝ)) hRne (ellipse 1)
    have hc : (⇑(Matrix.toLin' R) : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = R.mulVec := by ext x; simp
    rw [hc] at this
    rw [this, LinearMap.det_toLin', hd, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdpos))]

theorem OMA.solution : type_of% @OMA.S_mo_121477.main := sol_aux
