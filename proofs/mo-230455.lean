import OMAStatements.S_mo_230455
import Mathlib

open Matrix OMA.S_mo_230455

namespace Son18

lemma frob_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusSq A = (Aᴴ * A).trace.re := by
  unfold frobeniusSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma frob_conj {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    frobeniusSq (U * A * Uᴴ) = frobeniusSq A := by
  rw [frob_trace, frob_trace]
  congr 1
  have : (U * A * Uᴴ)ᴴ * (U * A * Uᴴ) = U * (Aᴴ * (Uᴴ * U) * A) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]


lemma row_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (h : W * Wᴴ = 1) (i : Fin n) :
    ∑ j, ‖W i j‖ ^ 2 = 1 := by
  have := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this
  have h2 : ∑ j, ((‖W i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  exact_mod_cast h2

lemma col_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (h : Wᴴ * W = 1) (j : Fin n) :
    ∑ i, ‖W i j‖ ^ 2 = 1 := by
  have := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this
  have h2 : ∑ i, ((‖W i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  exact_mod_cast h2

lemma frob_sub {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusSq (X - Y) = frobeniusSq X + frobeniusSq Y -
      2 * ∑ i, ∑ j, (X i j * star (Y i j)).re := by
  unfold frobeniusSq
  simp only [Matrix.sub_apply, Complex.sq_norm, Complex.normSq_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Complex.star_def]

lemma frob_diag {n : ℕ} (lams : Fin n → ℂ) : frobeniusSq (diagonal lams) = ∑ i, ‖lams i‖ ^ 2 := by
  unfold frobeniusSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
  · simp


lemma frob_main {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1)
    (lams ν : Fin n → ℂ) :
    frobeniusSq (diagonal lams - W * diagonal ν * Wᴴ) =
      ∑ i, ∑ j, ‖lams i - ν j‖ ^ 2 * ‖W i j‖ ^ 2 := by
  rw [frob_sub, frob_conj W (diagonal ν) h1, frob_diag, frob_diag]
  have hY : ∀ i, (W * diagonal ν * Wᴴ) i i = ∑ j, W i j * ν j * star (W i j) := by
    intro i
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hdiag : ∀ i, ∑ j, (diagonal lams i j * star ((W * diagonal ν * Wᴴ) i j)).re =
      (lams i * star ((W * diagonal ν * Wᴴ) i i)).re := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · simp
  have hcross : ∀ i, (lams i * star ((W * diagonal ν * Wᴴ) i i)).re =
      ∑ j, (lams i * star (ν j)).re * ‖W i j‖ ^ 2 := by
    intro i
    rw [hY, star_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : star (W i j * ν j * star (W i j)) = star (ν j) * ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      have hn : ((‖W i j‖ ^ 2 : ℝ) : ℂ) = W i j * (starRingEnd ℂ) (W i j) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [hn]
      simp only [star_mul, star_star, Complex.star_def, Complex.conj_conj]
      ring
    rw [this, ← mul_assoc, Complex.re_mul_ofReal]
  have key : ∀ i j, ‖lams i - ν j‖ ^ 2 * ‖W i j‖ ^ 2 = ‖lams i‖ ^ 2 * ‖W i j‖ ^ 2 +
      ‖ν j‖ ^ 2 * ‖W i j‖ ^ 2 - 2 * ((lams i * star (ν j)).re * ‖W i j‖ ^ 2) := by
    intro i j
    simp only [Complex.sq_norm, Complex.normSq_sub, Complex.star_def]
    ring
  simp_rw [hdiag, hcross, key, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∑ i, ∑ j, ‖lams i‖ ^ 2 * ‖W i j‖ ^ 2 = ∑ i, ‖lams i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, row_sum W h2, mul_one]
  have e2 : ∑ i, ∑ j, ‖ν j‖ ^ 2 * ‖W i j‖ ^ 2 = ∑ j, ‖ν j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, col_sum W h1, mul_one]
  have e3 : ∑ i, ∑ j, 2 * ((lams i * star (ν j)).re * ‖W i j‖ ^ 2) =
      2 * ∑ i, ∑ j, (lams i * star (ν j)).re * ‖W i j‖ ^ 2 := by
    simp only [Finset.mul_sum]
  rw [e1, e2, e3]

end Son18

theorem OMA.solution : type_of% @OMA.S_mo_230455.main := by
  intro n U V lams ν ⟨hU1, hU2⟩ ⟨hV1, hV2⟩
  set W : Matrix (Fin n) (Fin n) ℂ := Uᴴ * V with hW
  have hW1 : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Vᴴ * U * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU2, Matrix.mul_one, hV1]
  have hW2 : W * Wᴴ = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV2, Matrix.mul_one, hU1]
  have hU1' : ∀ X : Matrix (Fin n) (Fin n) ℂ, Uᴴ * (U * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have e : Uᴴ * (U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ) * Uᴴᴴ =
      diagonal lams - W * diagonal ν * Wᴴ := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc Uᴴ * (U * diagonal lams * Uᴴ) * U = Uᴴ * (U * (diagonal lams * (Uᴴ * U))) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal lams := by rw [hU1, Matrix.mul_one, hU1']
    · simp only [Matrix.mul_assoc]
  have hfrob : frobeniusSq (U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ) =
      ∑ i, ∑ j, ‖lams i - ν j‖ ^ 2 * ‖W i j‖ ^ 2 := by
    rw [← Son18.frob_main W hW1 hW2, ← e]
    symm
    exact Son18.frob_conj Uᴴ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact hU2)
  rw [hfrob]
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ‖W i j‖ ^ 2 with hM
  have hMds : M ∈ doublyStochastic ℝ (Fin n) := by
    refine ⟨fun i j => by simp [hM], ?_, ?_⟩
    · funext i
      simp [hM, Matrix.mulVec, dotProduct, Son18.row_sum W hW2 i]
    · funext j
      simp [hM, Matrix.vecMul, dotProduct, Son18.col_sum W hW1 j]
  obtain ⟨w, hw0, hw1, hwS⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hMds
  set g : Equiv.Perm (Fin n) → ℝ := fun σ => ∑ i, ‖lams i - ν (σ i)‖ ^ 2 with hg
  have hentry : ∀ i j, ‖W i j‖ ^ 2 = ∑ σ : Equiv.Perm (Fin n), w σ * (if σ i = j then 1 else 0) := by
    intro i j
    have := congrFun (congrFun hwS i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [← hM] at *
    have h2 : M i j = ‖W i j‖ ^ 2 := rfl
    rw [← h2, ← this]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have hrow : ∀ i, ∑ j, ‖lams i - ν j‖ ^ 2 * ‖W i j‖ ^ 2 =
      ∑ σ : Equiv.Perm (Fin n), w σ * ‖lams i - ν (σ i)‖ ^ 2 := by
    intro i
    simp_rw [hentry i, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (σ i)]
    · simp; ring
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hF : ∑ i, ∑ j, ‖lams i - ν j‖ ^ 2 * ‖W i j‖ ^ 2 = ∑ σ, w σ * g σ := by
    rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_comm]
    simp [hg, Finset.mul_sum]
  obtain ⟨σ0, _, hσ0⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  refine ⟨σ0, ?_⟩
  rw [hF]
  calc g σ0 = ∑ σ, w σ * g σ0 := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ σ, w σ * g σ := Finset.sum_le_sum fun σ _ =>
        mul_le_mul_of_nonneg_left (hσ0 σ (Finset.mem_univ σ)) (hw0 σ)
