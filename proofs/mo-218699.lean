import OMAStatements.S_mo_218699

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  refine ⟨?_, fun k => by ring⟩
  have hQ : Q *ᵥ (fun _ => (1 : ℝ)) = (1 / 2 : ℝ) • (fun _ => (1 : ℝ)) := by
    ext i; fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hQ, Matrix.mulVec_smul, ih, smul_smul, pow_succ]
    congr 1; ring
