import OMAStatements.S_mo_275039

open Matrix Set Bornology Function
open OMA.S_mo_275039

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275039.main) := by
  rintro ⟨n, _, _, _, A, _, _, _, h⟩
  refine h ∅ 0 id id isOpen_empty (fun y hy => absurd hy (Set.notMem_empty _)) ?_
  refine ⟨contDiffOn_id, contDiffOn_id, ⟨fun x _ => rfl, fun y hy => absurd hy (Set.notMem_empty _)⟩, ?_⟩
  intro x _
  have : (fderiv ℝ (id : E n → E n) x).toLinearMap = LinearMap.id := by
    rw [fderiv_id]; rfl
  rw [this, LinearMap.toMatrix'_id]
  exact one_mem _
