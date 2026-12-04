import OMAStatements.S_mo_97949
import Mathlib

open OMA.S_mo_97949

lemma adj_iff {A : Type} (u v : Fin 2 → A) : adj u v ↔ u 1 = v 0 := by
  constructor
  · rintro ⟨t, _, h1, h2, _⟩
    rw [← h1, h2]
  · intro h
    exact ⟨![u 0, u 1, v 1], rfl, rfl, h, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  refine ⟨![u 1, v 0], ?_, ?_⟩
  · simp only [adj_iff]
    exact ⟨rfl, rfl⟩
  · intro w hw
    simp only [adj_iff] at hw
    ext i
    fin_cases i
    · exact hw.1.symm
    · exact hw.2
