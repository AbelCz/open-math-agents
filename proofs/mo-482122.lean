import OMAStatements.S_mo_482122
import Mathlib.Analysis.Complex.Polynomial.Basic

open OMA.S_mo_482122

lemma son52_sz (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz]; simp

lemma son52_sz' (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]; exact son52_sz z hz

theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w z hw hz
    have hw' := hw.1
    rw [Matrix.mem_unitaryGroup_iff] at hw' ⊢
    unfold ψ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Matrix.star_eq_conjTranspose]
    rw [star_star, hw', son52_sz z hz, one_smul]
  · intro w w' z z'
    unfold ψ
    rw [star_mul', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · intro U hU
    have hU' := (Matrix.mem_unitaryGroup_iff.mp hU)
    have hd : U.det * star U.det = 1 := by
      have := congrArg Matrix.det hU'
      rwa [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at this
    have hdn : ‖U.det‖ = 1 := by
      rw [Complex.star_def, Complex.mul_conj', ] at hd
      have h2 : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast hd
      nlinarith [norm_nonneg U.det]
    obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_pow_nat_eq (star U.det) (by omega : 0 < n)
    have hzn : ‖z0‖ = 1 := by
      have : ‖z0‖ ^ n = 1 := by rw [← norm_pow, hz0]; simpa using hdn
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
    refine ⟨z0 • U, z0, ⟨?_, ?_⟩, hzn, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.star_eq_conjTranspose, hU',
        son52_sz' z0 hzn, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, hz0, mul_comm]
      rw [Complex.star_def, Complex.mul_conj', hdn]; simp
    · unfold ψ
      rw [smul_smul, son52_sz z0 hzn, one_smul]
  · intro w z hw hz
    unfold ψ
    constructor
    · intro h
      have hw1 : w = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        have := congrArg (fun M => z • M) h
        simp only [smul_smul, son52_sz' z hz, one_smul] at this
        exact this
      refine ⟨?_, hw1⟩
      have := hw.2
      rw [hw1, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at this
      exact this
    · rintro ⟨_, rfl⟩
      rw [smul_smul, son52_sz z hz, one_smul]
