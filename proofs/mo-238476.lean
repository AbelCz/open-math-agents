import OMAStatements.S_mo_238476
import Mathlib

open OMA.S_mo_238476 in
theorem OMA.solution : type_of% @OMA.S_mo_238476.main := by
  refine ⟨?_, ⟨fun _ => 1, by simp⟩⟩
  intro p hp
  have hcl : IsClosed {q : V × V × V | q.2.2 2 = 0} :=
    isClosed_eq ((continuous_apply 2).comp (continuous_snd.comp continuous_snd)) continuous_const
  have hsub : incidence ⊆ {q : V × V × V | q.2.2 2 = 0} := by
    rintro q ⟨h1, h2, h3⟩
    have hle : Submodule.span ℂ ({q.1, q.2.1} : Set V) ≤ LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2) := by
      rw [Submodule.span_le]
      intro v hv
      rcases hv with rfl | rfl
      · simpa using h1
      · simpa using h2
    have := hle h3
    simpa using this
  exact (closure_minimal hsub hcl) hp
