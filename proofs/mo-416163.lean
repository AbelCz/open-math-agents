import OMAStatements.S_mo_416163

open OMA.S_mo_416163

lemma hyper_act1 (g : Mat) (a : Tensor) : hyper (act1 g a) = Matrix.det g ^ 2 * hyper a := by
  simp only [hyper, act1, Fin.sum_univ_two, Matrix.det_fin_two]; ring

lemma hyper_act2 (g : Mat) (a : Tensor) : hyper (act2 g a) = Matrix.det g ^ 2 * hyper a := by
  simp only [hyper, act2, Fin.sum_univ_two, Matrix.det_fin_two]; ring

lemma hyper_act3 (g : Mat) (a : Tensor) : hyper (act3 g a) = Matrix.det g ^ 2 * hyper a := by
  simp only [hyper, act3, Fin.sum_univ_two, Matrix.det_fin_two]; ring

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  refine ⟨fun g a hg => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hyper_act1, hg]; ring
  · rw [hyper_act2, hg]; ring
  · rw [hyper_act3, hg]; ring
  · refine ⟨fun i j k => if i = j ∧ j = k then 1 else 0, fun _ _ _ => 0, ?_⟩
    simp [hyper]
