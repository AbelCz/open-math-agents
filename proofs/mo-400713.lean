import OMAStatements.S_mo_400713

namespace OMA.S_mo_400713
universe u

lemma son56_part1 {α : Type u} [MetricSpace α] {n : ℕ} (p : Fin n → α) (t : ℝ) :
    0 < (adjacency p t * adjacency p t * adjacency p t).trace ↔
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k := by
  classical
  have hent : ∀ i j k : Fin n, (adjacency p t i j) * (adjacency p t j k) * (adjacency p t k i) ≠ 0 ↔
      (i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k) := by
    intro i j k
    unfold adjacency candidate
    simp only [mul_ne_zero_iff]
    by_cases h1 : i ≠ j <;> by_cases h2 : j ≠ k <;> by_cases h3 : k ≠ i <;>
      by_cases h4 : t ≤ dist (p i) (p j) <;> by_cases h5 : t ≤ dist (p j) (p k) <;>
      by_cases h6 : t ≤ dist (p k) (p i) <;> simp [h1, h2, h3, h4, h5, h6, le_min_iff]
  have htr : (adjacency p t * adjacency p t * adjacency p t).trace =
      ∑ i, ∑ j, ∑ k, (adjacency p t i j) * (adjacency p t j k) * (adjacency p t k i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
  rw [htr]
  constructor
  · intro h
    obtain ⟨i, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 h)
    obtain ⟨j, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨k, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    exact ⟨i, j, k, (hent i j k).1 h3⟩
  · rintro ⟨i, j, k, h⟩
    have hp := Nat.pos_of_ne_zero ((hent i j k).2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ _, hp⟩

theorem son56_main : ∀ (α : Type u) [MetricSpace α] (n : ℕ) (p : Fin n → α),
    (∀ t : ℝ, let A := adjacency p t
      0 < (A * A * A).trace ↔
        ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k) ∧
    (3 ≤ n → ∃ (i j : Fin n), i ≠ j ∧
      (∀ t : ℝ, let A := adjacency p t
        0 < (A * A * A).trace ↔ t ≤ dist (p i) (p j))) := by
  intro α _ n p
  refine ⟨fun t => son56_part1 p t, fun hn => ?_⟩
  classical
  let T : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun x => x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.2.2 ≠ x.1
  have hne : T.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ?_⟩
    simp [T, Fin.ext_iff]
  obtain ⟨⟨a, b, c⟩, hT, hmax⟩ := Finset.exists_max_image T (fun x => candidate p x.1 x.2.1 x.2.2) hne
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  obtain ⟨hab, hbc, hca⟩ := hT
  have hpair : ∃ i j : Fin n, i ≠ j ∧ dist (p i) (p j) = candidate p a b c := by
    unfold candidate
    rcases min_choice (dist (p a) (p b)) (min (dist (p b) (p c)) (dist (p c) (p a))) with h | h
    · exact ⟨a, b, hab, h.symm⟩
    · rw [h]
      rcases min_choice (dist (p b) (p c)) (dist (p c) (p a)) with h' | h'
      · exact ⟨b, c, hbc, h'.symm⟩
      · exact ⟨c, a, hca, h'.symm⟩
  obtain ⟨i, j, hij, hd⟩ := hpair
  refine ⟨i, j, hij, fun t => ?_⟩
  show 0 < (adjacency p t * adjacency p t * adjacency p t).trace ↔ _
  rw [son56_part1, hd]
  constructor
  · rintro ⟨x, y, z, h1, h2, h3, h4⟩
    refine h4.trans ?_
    exact hmax ⟨x, y, z⟩ (by simp [T, h1, h2, h3])
  · intro h
    exact ⟨a, b, c, hab, hbc, hca, h⟩

end OMA.S_mo_400713

theorem OMA.solution : type_of% @OMA.S_mo_400713.main := OMA.S_mo_400713.son56_main
