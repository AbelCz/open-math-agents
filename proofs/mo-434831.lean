import OMAStatements.S_mo_434831
import Mathlib

open OMA.S_mo_434831 in
theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  refine ⟨?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => |v i|) ⟨0, Finset.mem_univ _⟩
    by_cases h : 0 ≤ v i
    · refine ⟨i, 1, Or.inl rfl, by simpa using h, by simpa using (abs_of_nonneg h ▸ hv i), ?_⟩
      intro j
      have := hi j (Finset.mem_univ _)
      rw [abs_of_nonneg h] at this
      simpa using this
    · refine ⟨i, -1, Or.inr rfl, by linarith, ?_, ?_⟩
      · have := hv i
        rw [abs_of_neg (not_le.mp h)] at this
        linarith
      · intro j
        have := hi j (Finset.mem_univ _)
        rw [abs_of_neg (not_le.mp h)] at this
        simpa using this
  · intro i j hi hj
    by_contra hne
    have a := hi j (Ne.symm hne)
    have b := hj i hne
    linarith
