import OMAStatements.S_arxiv_2611_19679

-- Problem: A discontinuous time to collision feedback: well posedness, regularity of the collision-time map, and residual stability of its Hamilton Jacobi approximations
-- Upstream: formal-conjectures statements/arxiv-2611.19679.lean:0 (declaration OMA.S_arxiv_2611_19679.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Son65
open OMA.S_arxiv_2611_19679

lemma ttc_eq (Z : Prediction) (T s : ℝ) (x : State) (c : ℝ) (h : firstContact Z T s x c) :
    ttc Z T s x = c - s := by
  obtain ⟨⟨⟨hc1, hc2⟩, hlb⟩, hcT, hneg⟩ := h
  unfold ttc
  have : IsLeast (insert T {r | r ∈ Set.Icc s T ∧ (Z s x r).1 = 0 ∧ (Z s x r).2 < 0}) c := by
    refine ⟨Or.inr ⟨hc1, hc2, hneg⟩, ?_⟩
    rintro r (rfl | ⟨hr1, hr2, _⟩)
    · exact hcT.le
    · exact hlb ⟨hr1, hr2⟩
  rw [this.csInf_eq]

theorem main_thm : ∀ (Z : Prediction) (T : ℝ),
    (∀ s ∈ Set.Icc 0 (T + 1), ∀ x, Z s x s = x) →
    (∀ s ∈ Set.Icc 0 (T + 1), ∀ (x : State) (r : ℝ), r ∈ Set.Icc 0 (T + 1) →
      ∀ u ∈ Set.Icc 0 (T + 1), Z r (Z s x r) u = Z s x u) →
    (∀ s ∈ Set.Icc 0 (T + 1), ∀ x,
      ContinuousOn (fun r => (Z s x r).1) (Set.Icc 0 (T + 1))) →
    ∀ s x, transversalDomain Z T s x → ∀ k, 0 ≤ k → k < ttc Z T s x →
    transversalDomain Z T (s + k) (Z s x (s + k)) ∧
      ttc Z T (s + k) (Z s x (s + k)) = ttc Z T s x - k := by
  intro Z T hid hcoc hcont s x hdom k hk0 hk
  obtain ⟨hs0, hsT, hx, c, hfc⟩ := hdom
  have hfc' := hfc
  obtain ⟨⟨⟨⟨hcs, hcT'⟩, hc0⟩, hlb⟩, hcT, hneg⟩ := hfc'
  have ht := ttc_eq Z T s x c hfc
  rw [ht] at hk
  have hsk : s + k < c := by linarith
  have hs1 : s ∈ Set.Icc 0 (T + 1) := ⟨hs0, by linarith⟩
  have hsk1 : s + k ∈ Set.Icc 0 (T + 1) := ⟨by linarith, by linarith⟩
  have hcoc' : ∀ r ∈ Set.Icc (s + k) T, Z (s + k) (Z s x (s + k)) r = Z s x r := by
    intro r hr
    exact hcoc s hs1 x (s + k) hsk1 r ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hpos : 0 < (Z s x (s + k)).1 := by
    by_contra hneg'
    rw [not_lt] at hneg'
    have hcon : ContinuousOn (fun r => (Z s x r).1) (Set.Icc s (s + k)) :=
      (hcont s hs1 x).mono (Set.Icc_subset_Icc hs0 (by linarith))
    have hfs : (Z s x s).1 = x.1 := by rw [hid s hs1 x]
    have hmem : (0:ℝ) ∈ Set.Icc ((fun r => (Z s x r).1) (s + k)) ((fun r => (Z s x r).1) s) := by
      refine ⟨hneg', ?_⟩
      show 0 ≤ (Z s x s).1
      rw [hfs]; exact hx.le
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (by linarith) hcon hmem
    have : c ≤ r := hlb ⟨⟨hr.1, by linarith [hr.2]⟩, hr0⟩
    linarith [hr.2]
  have hfc2 : firstContact Z T (s + k) (Z s x (s + k)) c := by
    refine ⟨⟨⟨⟨hsk.le, hcT'⟩, ?_⟩, ?_⟩, hcT, ?_⟩
    · rw [hcoc' c ⟨hsk.le, hcT'⟩]; exact hc0
    · rintro r ⟨hr1, hr2⟩
      rw [hcoc' r hr1] at hr2
      exact hlb ⟨⟨by linarith [hr1.1], hr1.2⟩, hr2⟩
    · rw [hcoc' c ⟨hsk.le, hcT'⟩]; exact hneg
  refine ⟨⟨hsk1.1, by linarith, hpos, c, hfc2⟩, ?_⟩
  rw [ttc_eq Z T _ _ c hfc2, ht]; ring

end Son65

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main := by
  exact Son65.main_thm
