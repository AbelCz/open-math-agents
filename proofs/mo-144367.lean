import OMAStatements.S_mo_144367

open OMA.S_mo_144367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := by
  intro h
  let B : GL (Fin 2) ℝ :=
    ⟨!![2, 0; 0, 1], !![1/2, 0; 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have key := h 2 1 B (by simp) (Submodule.span ℝ {![1, 1]})
  have h1 : Invariant ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) (Submodule.span ℝ {![1, 1]}) := by
    intro v hv
    simpa using hv
  have h2 := key.1 h1
  have hmem : ((B : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 1]) ∈ Submodule.span ℝ {![1, 1]} :=
    h2 _ (Submodule.subset_span rfl)
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  linarith
