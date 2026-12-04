import OMAStatements.S_arxiv_2504_04489

-- Problem: Paper BOAT
-- Upstream: formal-conjectures statements/arxiv-2504.04489.lean:0 (declaration OMA.S_arxiv_2504_04489.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

namespace OMA.Aux

open OMA.S_arxiv_2504_04489

lemma lin (a : ℕ → ℤ) (q : ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (q + a i) = k * q + partialSum a k := by
  unfold partialSum
  rw [Finset.sum_add_distrib]
  simp

lemma lower (a : ℕ → ℤ) (q : ℤ) (k N : ℕ) (hk : k ≤ N) :
    k * q + partialSum a k ≤ shiftedPositive a N q := by
  rw [← lin]
  unfold shiftedPositive
  calc ∑ i ∈ Finset.range k, (q + a i) ≤ ∑ i ∈ Finset.range k, max 0 (q + a i) :=
        Finset.sum_le_sum fun i _ => le_max_right _ _
    _ ≤ ∑ i ∈ Finset.range N, max 0 (q + a i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          fun i _ _ => le_max_left _ _

lemma attain (a : ℕ → ℤ) (q : ℤ) : ∀ N : ℕ, decreasingOn a N →
    ∃ k ≤ N, shiftedPositive a N q = k * q + partialSum a k := by
  intro N
  induction N with
  | zero => intro _; exact ⟨0, le_rfl, by simp [shiftedPositive, partialSum]⟩
  | succ N ih =>
    intro hd
    by_cases hs : 0 ≤ q + a N
    · refine ⟨N + 1, le_rfl, ?_⟩
      rw [← lin]
      unfold shiftedPositive
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < N + 1 := Finset.mem_range.mp hi
      have := hd i N (by omega) (by omega)
      exact max_eq_right (by linarith)
    · obtain ⟨k, hk, he⟩ := ih (fun i j hij hj => hd i j hij (by omega))
      refine ⟨k, by omega, ?_⟩
      rw [← he]
      unfold shiftedPositive
      rw [Finset.sum_range_succ, max_eq_left (by linarith)]
      simp

lemma upper (a : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k) : ∀ N : ℕ, k ≤ N → decreasingOn a N →
    shiftedPositive a N (-a (k - 1)) ≤ k * (-a (k - 1)) + partialSum a k := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro hd
    rw [← lin]
    unfold shiftedPositive
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < k := Finset.mem_range.mp hi
    have := hd i (k - 1) (by omega) (by omega)
    exact max_eq_right (by linarith)
  | succ N hN ih =>
    intro hd
    have h1 := ih (fun i j hij hj => hd i j hij (by omega))
    have h2 := hd (k - 1) N (by omega) (by omega)
    have h3 : shiftedPositive a (N + 1) (-a (k - 1)) = shiftedPositive a N (-a (k - 1)) := by
      unfold shiftedPositive
      rw [Finset.sum_range_succ, max_eq_left (by linarith)]
      simp
    rw [h3]
    exact h1

end OMA.Aux

open OMA.S_arxiv_2504_04489 OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04489.main := by
  intro n μ nu hμ hnu _
  constructor
  · intro h q
    obtain ⟨k, hk, he⟩ := attain μ q (n + 1) hμ
    have h1 := h k hk
    have h2 := lower nu q k (n + 1) hk
    linarith
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [partialSum]
    · have h1 := upper nu k hpos (n + 1) hk hnu
      have h2 := lower μ (-nu (k - 1)) k (n + 1) hk
      have h3 := h (-nu (k - 1))
      linarith
