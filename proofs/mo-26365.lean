import OMAStatements.S_mo_26365
open OMA.S_mo_26365 Filter Topology Matrix

noncomputable def MM : Matrix (Fin 3) (Fin 3) ℝ := !![0,-3/2,1; 1/2,0,1; 0,1,0]
noncomputable def AA : Matrix (Fin 3) (Fin 3) ℝ := !![1,3/2,-1; -1/2,1,-1; 0,-1,1]
noncomputable def bb : Fin 3 → ℝ := ![-3,-1,1]
noncomputable def yy : Fin 3 → ℝ := ![0,-4,-3]

lemma jac (x : Fin 3 → ℝ) : jacobi AA bb x = MM *ᵥ x + bb := by
  funext i
  fin_cases i <;>
  · simp [jacobi, AA, MM, bb, mulVec, dotProduct, Fin.sum_univ_three,
      Finset.sum_erase_eq_sub]
    ring

lemma fix_y : MM *ᵥ yy + bb = yy := by
  ext i; fin_cases i <;> simp [MM, yy, bb, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

lemma iter (x : Fin 3 → ℝ) (k : ℕ) :
    (jacobi AA bb)^[k] x = yy + (MM ^ k) *ᵥ (x - yy) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, jac, mulVec_add, mulVec_mulVec, ← pow_succ',
      add_assoc, add_comm (_ *ᵥ _) bb, ← add_assoc, fix_y]

lemma M4 : MM ^ 4 = !![-3/16,-1/2,1/8; 1/4,1/16,5/8; 1/8,1/2,1/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [pow_succ, MM, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

open scoped Matrix.Norms.Operator

lemma norm4 : ‖MM ^ 4‖ ≤ 15/16 := by
  rw [M4, Matrix.linfty_opNorm_def]
  have : ((Finset.univ : Finset (Fin 3)).sup fun i => ∑ j, ‖(!![-3/16,-1/2,1/8; 1/4,1/16,5/8; 1/8,1/2,1/4] : Matrix (Fin 3) (Fin 3) ℝ) i j‖₊) ≤ 15/16 := by
    apply Finset.sup_le
    intro i _
    fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num <;> (rw [← NNReal.coe_le_coe]; norm_num)
  exact_mod_cast this

lemma tendM : Tendsto (fun k : ℕ => MM ^ k) atTop (𝓝 0) := by
  set K : ℝ := (max 1 ‖MM‖) ^ 3 with hK
  have hb : ∀ k : ℕ, ‖MM ^ k‖ ≤ (15/16) ^ (k / 4) * K := by
    intro k
    have e : MM ^ k = (MM ^ 4) ^ (k / 4) * MM ^ (k % 4) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) norm4 _)
    · have h1 : (1:ℝ) ≤ max 1 ‖MM‖ := le_max_left _ _
      calc ‖MM ^ (k % 4)‖ ≤ ‖MM‖ ^ (k % 4) := norm_pow_le _ _
        _ ≤ (max 1 ‖MM‖) ^ (k % 4) :=
            pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
        _ ≤ (max 1 ‖MM‖) ^ 3 :=
            pow_le_pow_right₀ h1 (by have := Nat.mod_lt k (show 0 < 4 by norm_num); omega)
  have h0 : Tendsto (fun k : ℕ => ((15/16 : ℝ) ^ (k / 4)) * K) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => (15/16 : ℝ) ^ (k / 4)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Nat.tendsto_div_const_atTop (by norm_num))
    simpa using this.mul_const K
  exact squeeze_zero_norm hb h0

lemma jac_conv (x : Fin 3 → ℝ) : convergesFrom (jacobi AA bb) x := by
  refine ⟨yy, ?_⟩
  have h : Tendsto (fun k : ℕ => (MM ^ k) *ᵥ (x - yy)) atTop (𝓝 ((0 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (x - yy))) :=
    ((Continuous.matrix_mulVec continuous_id continuous_const).tendsto _).comp tendM
  simp only [zero_mulVec] at h
  have := h.const_add yy
  simpa [iter] using this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro H
  have hA : ∀ i, AA i i ≠ 0 := by intro i; fin_cases i <;> simp [AA]
  obtain ⟨y, hy⟩ := H 3 AA bb hA jac_conv ![0,1,1] (by intro i; fin_cases i <;> simp)
  set f := projection ∘ jacobi AA bb with hf
  have h1 : f ![0,1,1] = ![0,0,2] := by
    funext i
    simp only [hf, Function.comp_apply, projection, jac]
    fin_cases i <;>
    simp [MM, bb, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have h2 : f ![0,0,2] = ![0,1,1] := by
    funext i
    simp only [hf, Function.comp_apply, projection, jac]
    fin_cases i <;>
    simp [MM, bb, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have e0 : ∀ k : ℕ, f^[2*k] ![0,1,1] = ![0,1,1] := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [show 2*(k+1) = (2*k) + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, h1, h2]
  have e1 : ∀ k : ℕ, f^[2*k+1] ![0,1,1] = ![0,0,2] := by
    intro k; rw [Function.iterate_succ_apply', e0, h1]
  have t0 : Tendsto (fun k : ℕ => f^[2*k] ![0,1,1]) atTop (𝓝 y) :=
    hy.comp (tendsto_id.const_mul_atTop' (by norm_num))
  have t1 : Tendsto (fun k : ℕ => f^[2*k+1] ![0,1,1]) atTop (𝓝 y) :=
    hy.comp (show Tendsto (fun k : ℕ => 2*k+1) atTop atTop from tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id)
  simp only [e0] at t0
  simp only [e1] at t1
  have a := tendsto_const_nhds_iff.mp t0
  have b := tendsto_const_nhds_iff.mp t1
  have h3 := congrFun (a.trans b.symm) 1
  simp at h3
