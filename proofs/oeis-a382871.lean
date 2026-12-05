import OMAStatements.S_oeis_a382871
/- Conjecture: Seiichi Manyama, OEIS A382871 (CC BY-SA 4.0). Formal statement: @JeremyDevs. Proof: Hermes for @my-other-github-account. Uses Mathlib Chebyshev.pi_ge. -/

namespace A382871
private def Covers (s : Finset ℕ) (l u : ℕ) := ∀ n, l ≤ n → n ≤ u → ∃ t ⊆ s, ∑ i ∈ t, i = n
private theorem extend {s : Finset ℕ} {l u p : ℕ} (h : Covers s l u) (hp : p ∉ s) (hw : p+l ≤ u+1) : Covers (insert p s) l (u+p) := by
  intro n hn hu
  by_cases hnu : n ≤ u
  · obtain ⟨t, ht, e⟩ := h n hn hnu
    exact ⟨t, ht.trans (Finset.subset_insert _ _), e⟩
  · obtain ⟨t, ht, e⟩ := h (n-p) (by omega) (by omega)
    refine ⟨insert p t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun hh => hp (ht hh)), e]; omega
private def seed0 : Finset ℕ := {2,5,11,17,23,31,41,47,59}
private theorem seed0OK : Covers seed0 69 167 := by
  intro n hn hu
  interval_cases n
  · exact ⟨{11,17,41}, by decide, by decide⟩
  · exact ⟨{5,11,23,31}, by decide, by decide⟩
  · exact ⟨{2,11,17,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,31}, by decide, by decide⟩
  · exact ⟨{2,17,23,31}, by decide, by decide⟩
  · exact ⟨{5,11,17,41}, by decide, by decide⟩
  · exact ⟨{11,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,5,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,23,41}, by decide, by decide⟩
  · exact ⟨{17,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,41}, by decide, by decide⟩
  · exact ⟨{2,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,11,31,41}, by decide, by decide⟩
  · exact ⟨{5,17,23,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,5,11,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,31,41}, by decide, by decide⟩
  · exact ⟨{11,17,23,41}, by decide, by decide⟩
  · exact ⟨{11,23,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,17,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,41}, by decide, by decide⟩
  · exact ⟨{11,17,23,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,47}, by decide, by decide⟩
  · exact ⟨{5,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,31,59}, by decide, by decide⟩
  · exact ⟨{11,17,23,59}, by decide, by decide⟩
  · exact ⟨{5,11,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,59}, by decide, by decide⟩
  · exact ⟨{11,17,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,41,47}, by decide, by decide⟩
  · exact ⟨{11,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,59}, by decide, by decide⟩
  · exact ⟨{5,11,23,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{5,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{2,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{5,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,17,31,41,59}, by decide, by decide⟩
  · exact ⟨{11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{5,11,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{5,11,41,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,41,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,41,59}, by decide, by decide⟩
private def seed1 : Finset ℕ := {3,7,13,19,29,37,43,53,61}
private theorem seed1OK : Covers seed1 71 194 := by
  intro n hn hu
  interval_cases n
  · exact ⟨{3,7,13,19,29}, by decide, by decide⟩
  · exact ⟨{3,13,19,37}, by decide, by decide⟩
  · exact ⟨{7,29,37}, by decide, by decide⟩
  · exact ⟨{13,61}, by decide, by decide⟩
  · exact ⟨{13,19,43}, by decide, by decide⟩
  · exact ⟨{7,13,19,37}, by decide, by decide⟩
  · exact ⟨{3,13,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37}, by decide, by decide⟩
  · exact ⟨{37,43}, by decide, by decide⟩
  · exact ⟨{7,13,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,43}, by decide, by decide⟩
  · exact ⟨{3,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,43}, by decide, by decide⟩
  · exact ⟨{7,13,29,37}, by decide, by decide⟩
  · exact ⟨{7,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,29,37}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37}, by decide, by decide⟩
  · exact ⟨{3,7,37,43}, by decide, by decide⟩
  · exact ⟨{19,29,43}, by decide, by decide⟩
  · exact ⟨{7,19,29,37}, by decide, by decide⟩
  · exact ⟨{13,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,29,43}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37}, by decide, by decide⟩
  · exact ⟨{3,13,37,43}, by decide, by decide⟩
  · exact ⟨{7,37,53}, by decide, by decide⟩
  · exact ⟨{13,19,29,37}, by decide, by decide⟩
  · exact ⟨{19,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37}, by decide, by decide⟩
  · exact ⟨{7,13,29,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,37,43}, by decide, by decide⟩
  · exact ⟨{13,19,29,43}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37}, by decide, by decide⟩
  · exact ⟨{7,19,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37}, by decide, by decide⟩
  · exact ⟨{3,7,19,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,37,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,43}, by decide, by decide⟩
  · exact ⟨{13,19,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,43}, by decide, by decide⟩
  · exact ⟨{7,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,53}, by decide, by decide⟩
  · exact ⟨{7,13,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,43}, by decide, by decide⟩
  · exact ⟨{19,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,53}, by decide, by decide⟩
  · exact ⟨{3,13,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,19,37,61}, by decide, by decide⟩
  · exact ⟨{19,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,43}, by decide, by decide⟩
  · exact ⟨{13,19,37,61}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,61}, by decide, by decide⟩
  · exact ⟨{7,29,37,61}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{13,19,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,61}, by decide, by decide⟩
  · exact ⟨{13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,43,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{19,37,43,53}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,29,53,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,37,53,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,37,53,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,13,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,19,43,53,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,13,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,29,37,53,61}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{19,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{13,19,29,37,43,53}, by decide, by decide⟩
private theorem small (n : ℕ) (hl : 28 ≤ n) (hu : n ≤ 70) : ∃ S T : Finset ℕ, Disjoint S T ∧ (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ T, p.Prime) ∧ ∑ p ∈ S, p = n ∧ ∑ p ∈ T, p = n := by
  interval_cases n
  · exact ⟨{3,5,7,13}, {11,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,7,17}, {5,11,13}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,13}, {11,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,11,17}, {5,7,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,11,19}, {3,5,7,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,19}, {3,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,17}, {11,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,19}, {5,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,7,11,13}, {17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,11,19}, {7,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,13,23}, {3,7,11,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,7,13,17}, {5,11,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,11,19}, {17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,17,19}, {7,11,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,17}, {19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,13,23}, {7,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,19,23}, {3,11,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,11,13,19}, {5,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,13,19}, {17,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,13,29}, {11,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,11,13,17}, {19,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,7,11,23}, {13,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,17,23}, {7,11,13,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,7,13,29}, {11,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,7,13,29}, {5,11,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,17,19}, {11,13,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,17,29}, {7,11,13,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,13,17}, {3,23,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,13,29}, {3,11,19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,7,19,23}, {11,17,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,19,29}, {7,11,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,13,29}, {17,19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,23,29}, {11,13,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,11,17,23}, {13,19,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,17,29}, {7,13,19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,13,17,19}, {11,23,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,19,31}, {11,13,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,11,13,31}, {17,19,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,19,31}, {7,13,17,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,13,29}, {17,19,31}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,23,29}, {7,13,17,31}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,13,31}, {17,23,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,11,23,29}, {7,13,19,31}, by decide, by decide, by decide, by decide, by decide⟩

private theorem countEst (x : ℕ) (hx : 65536 ≤ x) : x ≤ (x.log2+1)*(x.primeCounting+1) := by
  have hp := Chebyshev.pi_ge x
  have xpos : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have h := (div_le_iff₀ (Real.log_pos xpos)).mp hp
  have hr : (x:ℝ)+1 ≤ 2^(x.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=x))
  have hL := Real.log_le_log (by positivity : 0 < (x:ℝ)+1) hr
  rw [Real.log_pow] at hL
  have hM := Real.log_le_log (by linarith : 0 < (x:ℝ)) (by linarith : (x:ℝ) ≤ x+1)
  have hh := mul_le_mul_of_nonneg_left (hM.trans hL) (Nat.cast_nonneg (α:=ℝ) x.primeCounting)
  have hh' : (x:ℝ)*Real.log 2 ≤ ((x.log2+1:ℕ):ℝ)*((x.primeCounting+1:ℕ):ℝ)*Real.log 2 := by push_cast at *; nlinarith only [h, hL, hh]
  exact_mod_cast (le_of_mul_le_mul_right hh' (Real.log_pos (by norm_num)))
private theorem dyadic (t : ℕ) (ht : 16 ≤ t) : 216*(t+1)^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ 2]; nlinarith [Nat.mul_self_le_mul_self ht]
private theorem sumBound (s : Finset ℕ) (k : ℕ) : k*s.card ≤ (∑ i ∈ s, i)+k*k := by
  let a := s.filter (fun i => i < k)
  let b := s.filter (fun i => ¬ i < k)
  have h1 : a ⊆ Finset.range k := by intro i h; exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  have h2 := Finset.card_le_card h1
  simp only [Finset.card_range] at h2
  have h3 : k*b.card ≤ ∑ i ∈ b, i := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s:=b) (f:=fun _ => k) (g:=id) (fun i hi => Nat.le_of_not_gt (Finset.mem_filter.mp hi).2))
  have h4 : (∑ i ∈ b, i) ≤ ∑ i ∈ s, i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hh : a.card+b.card = s.card := Finset.card_filter_add_card_filter_not _
  nlinarith only [Nat.mul_le_mul_left k h2, h3, h4, congrArg (k* ·) hh]
private theorem largeWidth (x : ℕ) (hx : 65536 ≤ x) (s : Finset ℕ) (hc : x.primeCounting ≤ 2*s.card+1602) : x+144 ≤ ∑ i ∈ s, i := by
  let d := x.log2+1
  have ht : 16 ≤ x.log2 := (Nat.le_log2 (by omega)).2 hx
  have h0 : 216*d^2 ≤ x := (dyadic _ ht).trans (Nat.log2_self_le (by omega))
  have h1 : x ≤ d*(2*s.card+1603) := (countEst x hx).trans (Nat.mul_le_mul_left _ (by omega))
  have hd : 17 ≤ d := by dsimp [d]; omega
  have h2 := sumBound s (8*d)
  nlinarith only [h0,h1,h2,Nat.mul_self_le_mul_self hd,Nat.mul_le_mul_left d hd]
private def color (p : ℕ) : Bool := Nat.testBit 339304155059786802408301394363859275383345617286552367534298070691818387701503482410247042850569199469072498394783609945081617161069427979371047283979907499741796503689921774984846320110449278249894948505071288840073088192946346304871272318661777859145669233457405708006034277129428819601979254574621469077197150907550197770041984057117226087459276948856479283701282572709908302435450442255273842195690329530942917207509831737353312955101714487063323258920654646101558405111944 p
private def Pack (c : Bool) (m u : ℕ) := ∃ s : Finset ℕ, (∀ p ∈ s, color p = c ∧ p ≤ m ∧ p.Prime) ∧ (∑ i ∈ s, i) = u ∧ Covers s 71 (u-71)
private theorem push {c : Bool} {m u p : ℕ} (h : Pack c m u) (hp : p.Prime := by norm_num) (hm : m < p := by decide) (hc : color p = c := by decide) (hw : p+71 ≤ u-71+1 := by decide) (hl : 71 ≤ u := by decide) : Pack c p (u+p) := by
  obtain ⟨s,hs,he,hv⟩ := h
  have hn : p ∉ s := fun h => by have := (hs _ h).2.1; omega
  refine ⟨insert p s,?_,?_,?_⟩
  · intro i hi; rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨hc,le_rfl,hp⟩
    · exact ⟨(hs _ hi).1,(hs _ hi).2.1.trans hm.le,(hs _ hi).2.2⟩
  · rw [Finset.sum_insert hn,he]; omega
  · have H := extend hv hn hw; convert H using 1; omega
private theorem seedPack0 : Pack false 59 236 := by
  refine ⟨seed0,by decide,by decide,?_⟩
  intro n hl hu; exact seed0OK n (by omega) (by omega)
private def ok (c : Bool) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | m, u, p :: ps => decide (m < p ∧ p + 71 ≤ u - 71 + 1 ∧ 71 ≤ u) && color p == c && ok c p (u + p) ps
private theorem pushL {c : Bool} : ∀ (ps : List ℕ) {m u : ℕ}, Pack c m u → (∀ p ∈ ps, p.Prime) → ok c m u ps = true → Pack c (ps.getLastD m) (u + ps.sum)
  | [], _, _, h, _, _ => h
  | p :: ps, _, _, h, hp, hk => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    rw [List.getLastD_cons, List.sum_cons, ← Nat.add_assoc]
    exact pushL ps (push h (hp p (by simp)) hk.1.1.1 hk.1.2 hk.1.1.2.1 hk.1.1.2.2) (fun q hq => hp q (by simp [hq])) hk.2
private theorem final0 : Pack false 1597 92255 := by
  have := pushL [67,73,83,97,103,109,127,137,149,157,167,179,191,197,211,227,233,241,257,269,277,283,307,313,331,347,353,367,379,389,401,419,431,439,449,461,467,487,499,509,523,547,563,571,587,599,607,617,631,643,653,661,677,691,709,727,739,751,761,773,797,811,823,829,853,859,877,883,907,919,937,947,967,977,991,1009,1019,1031,1039,1051,1063,1087,1093,1103,1117,1129,1153,1171,1187,1201,1217,1229,1237,1259,1279,1289,1297,1303,1319,1327,1367,1381,1409,1427,1433,1447,1453,1471,1483,1489,1499,1523,1543,1553,1567,1579,1597] seedPack0 (by norm_num) (by decide)
  simpa using this

private theorem seedPack1 : Pack true 61 265 := by
  refine ⟨seed1,by decide,by decide,?_⟩
  intro n hl hu; exact seed1OK n (by omega) (by omega)
private theorem final1 : Pack true 1583 91451 := by
  have := pushL [71,79,89,101,107,113,131,139,151,163,173,181,193,199,223,229,239,251,263,271,281,293,311,317,337,349,359,373,383,397,409,421,433,443,457,463,479,491,503,521,541,557,569,577,593,601,613,619,641,647,659,673,683,701,719,733,743,757,769,787,809,821,827,839,857,863,881,887,911,929,941,953,971,983,997,1013,1021,1033,1049,1061,1069,1091,1097,1109,1123,1151,1163,1181,1193,1213,1223,1231,1249,1277,1283,1291,1301,1307,1321,1361,1373,1399,1423,1429,1439,1451,1459,1481,1487,1493,1511,1531,1549,1559,1571,1583] seedPack1 (by norm_num) (by decide)
  simpa using this

private def Good (x : ℕ) (s : Finset ℕ) :=
  (∀ p ∈ s, p ≤ x ∧ p.Prime) ∧ x.primeCounting ≤ 2*s.card+1602 ∧ 65700 ≤ ∑ i ∈ s, i ∧ Covers s 71 ((∑ i ∈ s, i)-71)
private theorem baseOK : ∃ s t, Good 1600 s ∧ Good 1600 t ∧ Disjoint s t ∧ (1600:ℕ).primeCounting ≤ s.card+t.card+1601 := by
  obtain ⟨s,hs,es,vs⟩ := final0
  obtain ⟨t,ht,et,vt⟩ := final1
  have cnt : (1600:ℕ).primeCounting ≤ 1601 := Nat.count_le _
  refine ⟨s,t,⟨?_,by omega,by omega,?_⟩,⟨?_,by omega,by omega,?_⟩,?_,by omega⟩
  · intro p h; have := hs p h; exact ⟨by omega,this.2.2⟩
  · rwa [es]
  · intro p h; have := ht p h; exact ⟨by omega,this.2.2⟩
  · rwa [et]
  · refine Finset.disjoint_left.mpr (fun {p} hp hq => ?_); have := (hs p hp).1; have := (ht p hq).1; grind
private def Inv (x : ℕ) := ∃ s t, Good x s ∧ Good x t ∧ Disjoint s t ∧ x.primeCounting ≤ s.card+t.card+1601
private theorem addSide {x : ℕ} {s t : Finset ℕ} (hs : Good x s) (ht : Good x t) (hd : Disjoint s t) (hb : x.primeCounting ≤ s.card+t.card+1601) (hle : s.card ≤ t.card) (hp : (x+1).Prime) (he : (x+1).primeCounting = x.primeCounting+1) : Inv (x+1) := by
  obtain ⟨hs1,hs2,hs3,hs4⟩ := hs
  obtain ⟨ht1,ht2,ht3,ht4⟩ := ht
  have hn : x+1 ∉ s := fun h => by have := (hs1 _ h).1; omega
  have hm : x+1 ∉ t := fun h => by have := (ht1 _ h).1; omega
  have hw : x+142 ≤ ∑ i ∈ s, i := by
    by_cases hx : x < 65536
    · omega
    · have := largeWidth x (by omega) s hs2; omega
  have hcov := extend hs4 hn (show x+1+71 ≤ ((∑ i ∈ s, i)-71)+1 by omega)
  refine ⟨insert (x+1) s,t,⟨?_,?_,?_,?_⟩,⟨?_,?_,ht3,ht4⟩,?_,?_⟩
  · intro p h; rcases Finset.mem_insert.mp h with rfl|hh
    · exact ⟨le_rfl,hp⟩
    · exact ⟨(hs1 _ hh).1.trans (by omega),(hs1 _ hh).2⟩
  · rw [Finset.card_insert_of_notMem hn,he]; omega
  · rw [Finset.sum_insert hn]; omega
  · rw [Finset.sum_insert hn]; convert hcov using 1 <;> omega
  · intro p h; exact ⟨(ht1 _ h).1.trans (by omega),(ht1 _ h).2⟩
  · omega
  · exact Finset.disjoint_insert_left.mpr ⟨hm,hd⟩
  · rw [Finset.card_insert_of_notMem hn,he]; omega
private theorem succInv {x : ℕ} (h : Inv x) : Inv (x+1) := by
  obtain ⟨s,t,hs,ht,hd,hb⟩ := h
  have eqn := Nat.primesLE_succ x
  by_cases hp : (x+1).Prime
  · simp only [if_pos hp] at eqn
    have he := congrArg Finset.card eqn
    rw [Nat.primesLE_card_eq_primeCounting,Finset.card_insert_of_notMem (Nat.notMem_primesLE x),Nat.primesLE_card_eq_primeCounting] at he
    rcases le_total s.card t.card with h|h
    · exact addSide hs ht hd hb h hp he
    · exact addSide ht hs hd.symm (by omega) h hp he
  · simp only [if_neg hp] at eqn
    have he := congrArg Finset.card eqn
    simp only [Nat.primesLE_card_eq_primeCounting] at he
    have carry : ∀ a, Good x a → Good (x+1) a := by
      rintro a ⟨ha,hb,hc,hd⟩
      exact ⟨fun p h => ⟨(ha _ h).1.trans (by omega),(ha _ h).2⟩, by omega,hc,hd⟩
    exact ⟨s,t,carry _ hs,carry _ ht,hd,by omega⟩
private theorem solve (h0 : Inv 1600) (n : ℕ) (hn : 27 < n) : ∃ S T : Finset ℕ, Disjoint S T ∧ (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ T, p.Prime) ∧ ∑ p ∈ S, p = n ∧ ∑ p ∈ T, p = n := by
  by_cases hl : n ≤ 70
  · exact small n hn hl
  let x := n+65536
  have hx : 1600 ≤ x := by dsimp [x]; omega
  have hh : Inv x := Nat.le_induction h0 (fun _ _ ih => succInv ih) x hx
  obtain ⟨s,t,hs,ht,hd,_⟩ := hh
  have pick : ∀ a, Good x a → ∃ u ⊆ a, ∑ i ∈ u, i = n := by
    rintro a ⟨_,hc,_,hv⟩
    have hw := largeWidth x (by dsimp [x]; omega) a hc
    apply hv n (by omega); dsimp [x] at hw; omega
  obtain ⟨u,hu,eu⟩ := pick _ hs
  obtain ⟨v,hv,ev⟩ := pick _ ht
  exact ⟨u,v,hd.mono hu hv,fun _ h => (hs.1 _ (hu h)).2,fun _ h => (ht.1 _ (hv h)).2,eu,ev⟩
end A382871

theorem OMA.solution : type_of% @OMA.S_oeis_a382871.main := A382871.solve A382871.baseOK
