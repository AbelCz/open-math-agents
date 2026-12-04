import OMAStatements.S_arxiv_1910_06843
import Mathlib

open OMA.S_arxiv_1910_06843 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_06843.main := by
  intro a d μ α _ _
  ext ⟨i, j⟩
  simp only [withRectangle, Set.mem_preimage, Set.mem_setOf_eq, Prod.swap_prod_mk,
    YoungDiagram.mem_transpose, Prod.fst, Prod.snd]
  tauto
