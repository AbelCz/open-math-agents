import OMAStatements.S_mo_156921
import Mathlib

open OMA.S_mo_156921 Finset

theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β _ p f hp hs hdep hind b z
  have hY : ∑ b', pY p b' = 1 := by
    simp only [pY]
    rw [Finset.sum_comm]; exact hs
  by_cases hf : f 0 = f 1
  · by_cases hz : z = f 0
    · have hfb : f b = z := by
        subst hz; fin_cases b <;> simp [hf]
      have hsum : ∑ b' ∈ univ.filter (fun b' => f b' = z), pY p b' = 1 := by
        rw [← hY]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext b'
        simp only [mem_filter, mem_univ, true_and, iff_true]
        subst hz; fin_cases b' <;> simp [hf]
      rw [hsum, if_pos hfb]; ring
    · have hfb : f b ≠ z := by
        intro h; apply hz; rw [← h]
        fin_cases b <;> simp [hf]
      have hsum : ∑ b' ∈ univ.filter (fun b' => f b' = z), pY p b' = 0 := by
        apply Finset.sum_eq_zero
        intro b' hb'
        exfalso
        simp only [mem_filter, mem_univ, true_and] at hb'
        apply hz; rw [← hb']
        fin_cases b' <;> simp [hf]
      rw [hsum, if_neg hfb]; ring
  · exfalso
    obtain ⟨a0, b0, hne⟩ := hdep
    have h0 := hind a0 (f 0)
    have h1 := hind a0 (f 1)
    have hne01 : f 1 ≠ f 0 := fun h => hf h.symm
    simp [Finset.sum_filter, Fin.sum_univ_two, hf, hne01] at h0 h1
    fin_cases b0
    · exact hne (by simpa using h0)
    · exact hne (by simpa using h1)
