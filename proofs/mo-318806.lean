import OMAStatements.S_mo_318806
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  let P : ℝ → ℝ → Bool → Bool → ℝ := fun s t i j =>
    if ¬ 1 ≤ s ∧ 1 ≤ t then (1/2 : ℝ) else if i = j then 1 else 0
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j
    simp only [P]
    split_ifs <;> simp_all <;> norm_num
  · intro s t _ i
    cases i <;> simp only [P, Fintype.sum_bool] <;> split_ifs <;> simp_all <;> norm_num
  · intro t i j
    simp only [P]
    simp
  · intro s u t hsu hut i j
    have hs : 1 ≤ s → 1 ≤ u := fun h => le_trans h hsu
    have hu : 1 ≤ u → 1 ≤ t := fun h => le_trans h hut
    by_cases hA : ¬ 1 ≤ s ∧ 1 ≤ u <;> by_cases hB : ¬ 1 ≤ u ∧ 1 ≤ t
    · exfalso; tauto
    · have hC : (¬ 1 ≤ s ∧ 1 ≤ t) := by tauto
      clear hs hu hsu hut
      cases i <;> cases j <;> simp only [P, Fintype.sum_bool, if_pos hA, if_neg hB, if_pos hC] <;>
        split_ifs <;> first | (norm_num; done) | contradiction
    · have hC : (¬ 1 ≤ s ∧ 1 ≤ t) := by tauto
      clear hs hu hsu hut
      cases i <;> cases j <;> simp only [P, Fintype.sum_bool, if_neg hA, if_pos hB, if_pos hC] <;>
        split_ifs <;> first | (norm_num; done) | contradiction
    · have hC : ¬ (¬ 1 ≤ s ∧ 1 ≤ t) := by tauto
      clear hs hu hsu hut
      cases i <;> cases j <;> simp only [P, Fintype.sum_bool, if_neg hA, if_neg hB, if_neg hC] <;>
        split_ifs <;> first | (norm_num; done) | contradiction
  · intro hcont
    have hf : (fun t : ℝ => P 0 t false true) 1 = 1/2 := by simp [P]
    have h1 : Tendsto (fun t : ℝ => P 0 t false true) (𝓝[<] 1) (𝓝 (1/2)) := by
      rw [← hf]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => P 0 t false true) (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t < 1 := ht
      simp [P, not_le.2 ht']
    have := tendsto_nhds_unique h1 h2
    norm_num at this
