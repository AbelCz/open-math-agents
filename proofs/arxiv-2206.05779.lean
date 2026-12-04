import OMAStatements.S_arxiv_2206_05779
import Mathlib

namespace OMA.S_arxiv_2206_05779

private lemma error_pos (n : ℕ) : 0 < error n := by unfold error; positivity

private lemma exists_oracle {k : ℕ} (z : Fin k → ℝ) : ∃ o, IsOracle z o := by
  refine ⟨fun n i => (⌊z i * (2 : ℝ) ^ (n + 1)⌋, n + 1), ?_⟩
  intro n
  rw [dist_pi_lt_iff (error_pos n)]
  intro i
  have hD : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have h1 := Int.floor_le (z i * (2 : ℝ) ^ (n + 1))
  have h2 := Int.lt_floor_add_one (z i * (2 : ℝ) ^ (n + 1))
  have he : error n * (2 : ℝ) ^ (n + 1) = 2 := by
    unfold error
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  show dist (((⌊z i * (2 : ℝ) ^ (n + 1)⌋ : ℤ) : ℝ) / (2 : ℝ) ^ (n + 1)) (z i) < error n
  rw [Real.dist_eq]
  set a : ℝ := ((⌊z i * (2 : ℝ) ^ (n + 1)⌋ : ℤ) : ℝ) with ha
  have hw : (a / (2 : ℝ) ^ (n + 1) - z i) * (2 : ℝ) ^ (n + 1) = a - z i * (2 : ℝ) ^ (n + 1) := by
    field_simp
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_right _ hD.le
    rw [hw, neg_mul, he]; linarith
  · apply lt_of_mul_lt_mul_right _ hD.le
    rw [hw, he]; linarith

private lemma exists_slack (a b : ℕ → ℝ) (h : ∀ j, a j < b j) (N : ℕ) :
    ∃ δ > 0, ∀ j < N, a j + δ ≤ b j := by
  induction N with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨δ, hδ, hj⟩ := ih
    refine ⟨min δ (b N - a N), lt_min hδ (sub_pos.mpr (h N)), fun j hjN => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjN with h' | rfl
    · have := hj j h'
      have := min_le_left δ (b N - a N)
      linarith
    · have := min_le_right δ (b j - a j)
      linarith

end OMA.S_arxiv_2206_05779

open OMA.S_arxiv_2206_05779 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have hn' : error n < ε / 2 := hn
  obtain ⟨o, ho⟩ := exists_oracle x.val
  obtain ⟨q, hq, hqd⟩ := hcorrect x o ho n
  obtain ⟨N, hN⟩ := hfinite n o q hq
  obtain ⟨δ, hδ, hslack⟩ := exists_slack (fun j => dist (value (o j)) x.val) error ho N
  refine ⟨δ, hδ, fun y hy => ?_⟩
  obtain ⟨o', ho'⟩ := exists_oracle y.val
  have hoth : IsOracle y.val (fun j => if j < N then o j else o' j) := by
    intro j
    by_cases hj : j < N
    · simp only [hj, if_true]
      have h1 := hslack j hj
      have h2 : dist x.val y.val < δ := by
        rw [← Subtype.dist_eq, dist_comm]; exact hy
      calc dist (value (o j)) y.val ≤ dist (value (o j)) x.val + dist x.val y.val :=
            dist_triangle _ _ _
        _ < error j := by linarith
    · simp only [hj, if_false]
      exact ho' j
  obtain ⟨q', hq', hqd'⟩ := hcorrect y _ hoth n
  have h3 := hN (fun j => if j < N then o j else o' j) (fun j hj => by simp [hj])
  rw [h3] at hq'
  obtain rfl : q = q' := by simpa using hq'
  calc dist (f y) (f x) ≤ dist (f y) (value q) + dist (value q) (f x) := dist_triangle _ _ _
    _ < ε := by rw [dist_comm (f y)]; linarith
