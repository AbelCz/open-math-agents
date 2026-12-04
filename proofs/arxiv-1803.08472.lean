import OMAStatements.S_arxiv_1803_08472

-- Problem: A positive formula for the Ehrhart-like polynomials from root system chip-firing
-- Upstream: formal-conjectures statements/arxiv-1803.08472.lean:0 (declaration OMA.S_arxiv_1803_08472.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_1803_08472 in
lemma OMA.tri_sub : triangle ⊆ {q : ℝ × ℝ | q.2 - q.1 ≤ 3 ∧ 6 ≤ 3 * q.1 + 2 * q.2 ∧ 4 * q.1 + q.2 ≤ 8} := by
  apply convexHull_min
  · intro q hq
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      smul_eq_mul] at hx hy ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨g1, g2, g3⟩ := hy
    have hb' : b = 1 - a := by linarith
    subst hb'
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

open OMA.S_arxiv_1803_08472 in
lemma OMA.v1 : ((0, 3) : ℝ × ℝ) ∈ triangle := subset_convexHull ℝ _ (by simp [vertices])

open OMA.S_arxiv_1803_08472 in
lemma OMA.v2 : ((1, 4) : ℝ × ℝ) ∈ triangle := subset_convexHull ℝ _ (by simp [vertices])

open OMA.S_arxiv_1803_08472 in
lemma OMA.v3 : ((2, 0) : ℝ × ℝ) ∈ triangle := subset_convexHull ℝ _ (by simp [vertices])

open OMA.S_arxiv_1803_08472 in
lemma OMA.comb {p q : ℝ × ℝ} (hp : p ∈ triangle) (hq : q ∈ triangle) (a : ℝ) (h0 : 0 ≤ a)
    (h1 : a ≤ 1) : (a * p.1 + (1 - a) * q.1, a * p.2 + (1 - a) * q.2) ∈ triangle := by
  have h := (convex_convexHull ℝ vertices) hp hq h0 (by linarith : (0 : ℝ) ≤ 1 - a) (by ring)
  have e : a • p + (1 - a) • q = (a * p.1 + (1 - a) * q.1, a * p.2 + (1 - a) * q.2) := by
    ext <;> simp
  rw [e] at h
  exact h

open OMA.S_arxiv_1803_08472 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main := by
  have hmid : ((1, 3 / 2) : ℝ × ℝ) ∈ triangle := by
    have h := OMA.comb OMA.v1 OMA.v3 (1 / 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have h12 : ((1, 2) : ℝ × ℝ) ∈ triangle := by
    have h := OMA.comb OMA.v2 hmid (1 / 5) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have h13 : ((1, 3) : ℝ × ℝ) ∈ triangle := by
    have h := OMA.comb OMA.v2 hmid (3 / 5) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  constructor
  · ext d
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨q, hq, hd⟩
      obtain ⟨h1, h2, h3⟩ := OMA.tri_sub hq
      constructor
      · have : (-2 : ℝ) ≤ (d : ℝ) := by rw [← hd]; linarith
        exact_mod_cast this
      · have : (d : ℝ) ≤ 3 := by rw [← hd]; linarith
        exact_mod_cast this
    · rintro ⟨h1, h2⟩
      have h1' : (-2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
      have h2' : (d : ℝ) ≤ 3 := by exact_mod_cast h2
      refine ⟨_, OMA.comb OMA.v1 OMA.v3 (((d : ℝ) + 2) / 5) (by linarith) (by linarith), ?_⟩
      simp only
      ring
  · ext d
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hq, hd⟩
      obtain ⟨h1, h2, h3⟩ := OMA.tri_sub hq
      simp only at h1 h2 h3
      have g1 : y - x ≤ 3 := by exact_mod_cast h1
      have g2 : 6 ≤ 3 * x + 2 * y := by exact_mod_cast h2
      have g3 : 4 * x + y ≤ 8 := by exact_mod_cast h3
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨2, 0, by simpa using OMA.v3, by norm_num⟩
      · exact ⟨1, 2, by simpa using h12, by norm_num⟩
      · exact ⟨1, 3, by simpa using h13, by norm_num⟩
      · exact ⟨0, 3, by simpa using OMA.v1, by norm_num⟩
