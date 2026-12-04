import OMAStatements.S_mo_39936
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E IsLine p q h
  obtain ⟨e, he⟩ := h
  refine ⟨e, he, ?_⟩
  intro e' he'
  haveI := p.epi
  apply Iso.ext
  rw [← cancel_epi p.quotient, he', he]
