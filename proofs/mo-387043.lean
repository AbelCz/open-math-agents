import OMAStatements.S_mo_387043
import Mathlib
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

theorem son18_entry_le {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n ℝ) (j i : n) :
    |N j i| ≤ ‖N‖ := by
  have h := Matrix.l2_opNorm_mulVec N (EuclideanSpace.single i (1:ℝ))
  have h1 : ‖(EuclideanSpace.single i (1:ℝ))‖ = 1 := by simp
  rw [h1, mul_one] at h
  calc |N j i| = ‖(WithLp.toLp 2 (N.mulVec (EuclideanSpace.single i (1:ℝ)).ofLp)) j‖ := by
        simp [Matrix.mulVec, dotProduct]
    _ ≤ ‖WithLp.toLp 2 (N.mulVec (EuclideanSpace.single i (1:ℝ)).ofLp)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖N‖ := h

theorem son18_norm_le_sum {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n ℝ) :
    ‖N‖ ≤ ∑ j, ∑ i, |N j i| := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro x
  change ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) N) x‖ ≤ _
  have hy : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) N) x‖ ≤ ∑ j, ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) N) x) j‖ := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_iff.mpr
    exact ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)⟩
  refine hy.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) N) x) j = ∑ i, N j i * x i := by
    rw [Matrix.ofLp_toEuclideanCLM]; rfl
  rw [e, Finset.sum_mul, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have hx : |x.ofLp i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _) |>.trans_eq (by ring)

theorem son18_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (s : ℝ) :
    exp (s • A) = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      diagonal (fun i => Real.exp (s * hA.eigenvalues i)) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  have hUu : U * star U = 1 := by
    have := (Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2); simpa [hU] using this
  have hUu' : star U * U = 1 := by
    have := (Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2); simpa [hU] using this
  have hsp := hA.spectral_theorem
  have h1 : s • A = U * diagonal (fun i => s * hA.eigenvalues i) * star U := by
    conv_lhs => rw [hsp]
    simp only [RCLike.ofReal_real_eq_id, Function.comp_id, Unitary.conjStarAlgAut_apply, hU]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    simp [Matrix.diagonal_apply]
  have hunit : IsUnit U := by
    exact ⟨⟨U, star U, hUu, hUu'⟩, rfl⟩
  have hinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hUu
  rw [h1, ← hinv, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv]
  congr 2
  ext i j
  simp [Matrix.diagonal_apply, Real.exp_eq_exp_ℝ]

theorem son18_key {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ =
      ‖diagonal (fun j => Real.exp (t / 2 * hB.eigenvalues j)) *
        (star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
        diagonal (fun i => Real.exp (t / 2 * hA.eigenvalues i))‖ ^ 2 := by
  set Ua : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUa
  set Ub : Matrix (Fin n) (Fin n) ℝ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUb
  have hsA : ∀ s : ℝ, star (exp (s • A)) = exp (s • A) := by
    intro s
    rw [son18_exp A hA s]
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.diagonal_conjTranspose]
  have hsB : ∀ s : ℝ, star (exp (s • B)) = exp (s • B) := by
    intro s
    rw [son18_exp B hB s]
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.diagonal_conjTranspose]
  have h2 : exp (t • A) = exp ((t / 2) • A) * exp ((t / 2) • A) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; congr 2; ring
  have hP : exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B) =
      (exp ((t / 2) • B) * exp ((t / 2) • A)) * star (exp ((t / 2) • B) * exp ((t / 2) • A)) := by
    rw [star_mul, hsA, hsB, h2]; simp only [Matrix.mul_assoc]
  have hZ : exp ((t / 2) • B) * exp ((t / 2) • A) =
      Ub * (diagonal (fun j => Real.exp (t / 2 * hB.eigenvalues j)) * (star Ub * Ua) *
        diagonal (fun i => Real.exp (t / 2 * hA.eigenvalues i))) * star Ua := by
    rw [son18_exp A hA, son18_exp B hB, ← hUa, ← hUb]
    simp only [Matrix.mul_assoc]
  have e1 : ∀ M : Matrix (Fin n) (Fin n) ℝ, ‖Ub * M‖ = ‖M‖ := fun M =>
    CStarRing.norm_coe_unitary_mul hB.eigenvectorUnitary M
  have e2 : ∀ M : Matrix (Fin n) (Fin n) ℝ, ‖M * star Ua‖ = ‖M‖ := fun M =>
    CStarRing.norm_mul_coe_unitary M (star hA.eigenvectorUnitary)
  rw [hP]
  have h3 := CStarRing.norm_self_mul_star (x := exp ((t / 2) • B) * exp ((t / 2) • A))
  rw [h3, hZ, ← sq, e2, e1]

theorem son18_main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ ≤ C) ↔
      ∀ i j, ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i j ≠ 0 →
        hA.eigenvalues i + hB.eigenvalues j ≤ 0 := by
  intro n A B hA hB
  set Ua : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUa
  set Ub : Matrix (Fin n) (Fin n) ℝ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUb
  have hW : ∀ i j, (star Ua * Ub) i j = (star Ub * Ua) j i := by
    intro i j
    simp [Matrix.mul_apply, mul_comm]
  have hN : ∀ (t : ℝ) j i, (diagonal (fun j => Real.exp (t / 2 * hB.eigenvalues j)) *
        (star Ub * Ua) * diagonal (fun i => Real.exp (t / 2 * hA.eigenvalues i))) j i =
        Real.exp (t / 2 * hB.eigenvalues j) * (star Ub * Ua) j i * Real.exp (t / 2 * hA.eigenvalues i) := by
    intro t j i
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have key := son18_key A B hA hB
  constructor
  · rintro ⟨C, hC⟩ i j hne
    rw [hW] at hne
    by_contra hpos
    push_neg at hpos
    set w := (star Ub * Ua) j i with hw
    set c := hA.eigenvalues i + hB.eigenvalues j with hc
    have hw2 : 0 < w ^ 2 := by positivity
    have hbound : ∀ t : ℝ, 0 ≤ t → w ^ 2 * (1 + t * c) ≤ C := by
      intro t ht
      have h1 := son18_entry_le (diagonal (fun j => Real.exp (t / 2 * hB.eigenvalues j)) *
        (star Ub * Ua) * diagonal (fun i => Real.exp (t / 2 * hA.eigenvalues i))) j i
      rw [hN] at h1
      have h2 := hC t ht
      rw [key] at h2
      have h3 : |Real.exp (t / 2 * hB.eigenvalues j) * w * Real.exp (t / 2 * hA.eigenvalues i)| = |w| * Real.exp (t / 2 * c) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have : Real.exp (t / 2 * c) = Real.exp (t / 2 * hB.eigenvalues j) * Real.exp (t / 2 * hA.eigenvalues i) := by
          rw [← Real.exp_add, hc]; congr 1; ring
        rw [this]; ring
      rw [h3] at h1
      have h4 : (|w| * Real.exp (t / 2 * c)) ^ 2 ≤ C :=
        le_trans (pow_le_pow_left₀ (by positivity) h1 2) h2
      have h5 : (|w| * Real.exp (t / 2 * c)) ^ 2 = w ^ 2 * Real.exp (t * c) := by
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [h5] at h4
      have h6 : 1 + t * c ≤ Real.exp (t * c) := by linarith [Real.add_one_le_exp (t * c)]
      nlinarith
    have hcpos : 0 < c := by rw [hc]; exact hpos
    have := hbound ((|C| + 1) / (w ^ 2 * c)) (by positivity)
    have e : w ^ 2 * (1 + (|C| + 1) / (w ^ 2 * c) * c) = w ^ 2 + (|C| + 1) := by
      field_simp
    rw [e] at this
    linarith [le_abs_self C, sq_nonneg w]
  · intro h
    refine ⟨(∑ j, ∑ i, |(star Ub * Ua) j i|) ^ 2, fun t ht => ?_⟩
    rw [key]
    have h1 := son18_norm_le_sum (diagonal (fun j => Real.exp (t / 2 * hB.eigenvalues j)) *
        (star Ub * Ua) * diagonal (fun i => Real.exp (t / 2 * hA.eigenvalues i)))
    have h2 : ∑ j, ∑ i, |(diagonal (fun j => Real.exp (t / 2 * hB.eigenvalues j)) *
        (star Ub * Ua) * diagonal (fun i => Real.exp (t / 2 * hA.eigenvalues i))) j i| ≤
        ∑ j, ∑ i, |(star Ub * Ua) j i| := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      rw [hN]
      by_cases h0 : (star Ub * Ua) j i = 0
      · simp [h0]
      · have hle := h i j (by rw [hW]; exact h0)
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have : Real.exp (t / 2 * hB.eigenvalues j) * Real.exp (t / 2 * hA.eigenvalues i) ≤ 1 := by
          rw [← Real.exp_add, ← Real.exp_zero]
          apply Real.exp_le_exp.2
          nlinarith
        nlinarith [abs_nonneg ((star Ub * Ua) j i), Real.exp_pos (t / 2 * hB.eigenvalues j),
          Real.exp_pos (t / 2 * hA.eigenvalues i)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2

theorem OMA.solution : type_of% @OMA.S_mo_387043.main := son18_main
