import OMAStatements.S_mo_266591
import Mathlib

open Classical in
lemma ball_card {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hd : ∀ w, G.degree w ≤ 3) (D : ℕ) :
    (Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ D)).card ≤
      ∑ i ∈ Finset.range (D + 1), 3 ^ i := by
  induction D with
  | zero =>
    have : (Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ 0)) ⊆ {v} := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨p, hp⟩ := hw
      have h0 : p.length = 0 := by omega
      have := SimpleGraph.Walk.eq_of_length_eq_zero h0
      simp [this]
    simpa using (Finset.card_le_card this).trans (by simp)
  | succ D ih =>
    have hsub : (Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ D + 1)) ⊆
        insert v ((Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ D)).biUnion
          (fun u => G.neighborFinset u)) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨p, hp⟩ := hw
      by_cases hwv : w = v
      · simp [hwv]
      · apply Finset.mem_insert_of_mem
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset]
        have hr := p.reverse
        cases hq : p.reverse with
        | nil => exact absurd rfl hwv
        | cons h q =>
          rename_i u
          refine ⟨u, ⟨q.reverse, ?_⟩, h.symm⟩
          have := congrArg SimpleGraph.Walk.length hq
          simp at this
          simp
          omega
    calc _ ≤ (insert v ((Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ D)).biUnion
          (fun u => G.neighborFinset u))).card := Finset.card_le_card hsub
      _ ≤ 1 + ((Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ D)).biUnion
          (fun u => G.neighborFinset u)).card := by
            exact (Finset.card_insert_le _ _).trans (by omega)
      _ ≤ 1 + ∑ u ∈ (Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ D)),
          (G.neighborFinset u).card := by
            gcongr; exact Finset.card_biUnion_le
      _ ≤ 1 + ∑ u ∈ (Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ D)), 3 := by
            gcongr with u hu
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hd u
      _ ≤ 1 + 3 * ∑ i ∈ Finset.range (D + 1), 3 ^ i := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
            gcongr
      _ = ∑ i ∈ Finset.range (D + 1 + 1), 3 ^ i := by
            conv_rhs => rw [Finset.sum_range_succ' (fun i => 3 ^ i) (D + 1)]
            rw [Finset.mul_sum]
            simp [pow_succ, mul_comm, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  intro V _ _ G _ D v hd hw
  classical
  have h := ball_card G v hd D
  have : (Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ D)) = Finset.univ := by
    ext w; simp [hw w]
  rw [this] at h
  simpa using h
