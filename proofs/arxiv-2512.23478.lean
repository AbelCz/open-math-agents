import OMAStatements.S_arxiv_2512_23478
import Mathlib

open OMA.S_arxiv_2512_23478 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_23478.main := by
  classical
  intro V _ _ _ roots S hN α hα hα0 hex
  have hchain : IsChain (· ≤ ·) {P : Submodule ℂ V | P ∈ S ∧ α ∈ P} := by
    rintro P ⟨hPS, hPα⟩ Q ⟨hQS, hQα⟩ hne
    by_contra h
    simp only [not_or] at h
    obtain ⟨h1, h2⟩ := h
    have hT := hN {P, Q} (by
        intro X hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl <;> assumption) (by
        intro A hA B hB hAB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
        · exact absurd rfl hAB
        · exact ⟨h1, h2⟩
        · exact ⟨h2, h1⟩
        · exact absurd rfl hAB)
    have hd := (Finset.supIndep_pair hne).mp hT.1
    simp only [id] at hd
    exact hα0 (Submodule.disjoint_def.mp hd α hPα hQα)
  refine ⟨hchain, ?_⟩
  have hne : (S.filter (fun P => α ∈ P)).Nonempty := by
    obtain ⟨P, hP, hPα⟩ := hex
    exact ⟨P, Finset.mem_filter.mpr ⟨hP, hPα⟩⟩
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image _ (fun P : Submodule ℂ V => Module.finrank ℂ P) hne
  rw [Finset.mem_filter] at hP
  have hleast : IsLeast {Q : Submodule ℂ V | Q ∈ S ∧ α ∈ Q} P := by
    refine ⟨hP, ?_⟩
    rintro Q ⟨hQS, hQα⟩
    by_cases hPQ : P = Q
    · rw [hPQ]
    · rcases hchain hP ⟨hQS, hQα⟩ hPQ with h | h
      · exact h
      · have := hmin Q (Finset.mem_filter.mpr ⟨hQS, hQα⟩)
        exact (Submodule.eq_of_le_of_finrank_le h this).symm.le
  exact ⟨P, hleast, fun Q hQ => hQ.unique hleast⟩
