import OMAStatements.S_arxiv_2009_10383

-- Problem: Consistency of a nonparametric least squares estimator in integer-valued GARCH models
-- Upstream: formal-conjectures statements/arxiv-2009.10383.lean:0 (declaration OMA.S_arxiv_2009_10383.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2009_10383 in
lemma OMA.iter_mem (M L1 L2 : ℝ) (g : ℝ → ℕ → ℝ) (hM : 0 ≤ M) (hg : InClass M L1 L2 g)
    (y : ℕ → ℕ) (t : ℕ) : iter g 0 y t ∈ Set.Icc (0:ℝ) M := by
  induction t with
  | zero => exact hg.1 0 ⟨le_refl _, hM⟩ _
  | succ t ih => exact hg.1 _ ih _

open OMA.S_arxiv_2009_10383 in
lemma OMA.le_supDist (M L1 L2 : ℝ) (g h : ℝ → ℕ → ℝ)
    (hg : InClass M L1 L2 g) (hh : InClass M L1 L2 h) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) M) (y : ℕ) :
    |g x y - h x y| ≤ supDist M g h := by
  have hb : BddAbove (Set.range fun p : Set.Icc (0:ℝ) M × ℕ => |g p.1 p.2 - h p.1 p.2|) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨p, rfl⟩
    have h1 := hg.1 p.1 p.1.2 p.2
    have h2 := hh.1 p.1 p.1.2 p.2
    simp only [Set.mem_Icc] at h1 h2
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  exact le_ciSup hb (⟨⟨x, hx⟩, y⟩ : Set.Icc (0:ℝ) M × ℕ)

open OMA.S_arxiv_2009_10383 in
lemma OMA.iter_diff (M L1 L2 : ℝ) (g h : ℝ → ℕ → ℝ) (hM : 0 ≤ M) (hL1 : 0 ≤ L1) (hL : L1 < 1)
    (hg : InClass M L1 L2 g) (hh : InClass M L1 L2 h) (y : ℕ → ℕ) (t : ℕ) :
    |iter g 0 y t - iter h 0 y t| ≤ supDist M g h / (1 - L1) := by
  have hD0 : 0 ≤ supDist M g h :=
    le_trans (abs_nonneg _) (OMA.le_supDist M L1 L2 g h hg hh 0 ⟨le_refl _, hM⟩ 0)
  have h1 : 0 < 1 - L1 := by linarith
  have key : supDist M g h ≤ supDist M g h / (1 - L1) := by
    rw [le_div_iff₀ h1]; nlinarith
  induction t with
  | zero => exact le_trans (OMA.le_supDist M L1 L2 g h hg hh 0 ⟨le_refl _, hM⟩ _) key
  | succ t ih =>
    have ha := OMA.iter_mem M L1 L2 g hM hg y t
    have hb := OMA.iter_mem M L1 L2 h hM hh y t
    have e1 := hg.2 _ ha _ hb (y (t+1)) (y (t+1))
    have e2 := OMA.le_supDist M L1 L2 g h hg hh _ hb (y (t+1))
    simp only [sub_self, abs_zero, mul_zero, add_zero] at e1
    show |g (iter g 0 y t) (y (t+1)) - h (iter h 0 y t) (y (t+1))| ≤ _
    have e3 : |g (iter g 0 y t) (y (t+1)) - h (iter h 0 y t) (y (t+1))| ≤
        |g (iter g 0 y t) (y (t+1)) - g (iter h 0 y t) (y (t+1))| +
        |g (iter h 0 y t) (y (t+1)) - h (iter h 0 y t) (y (t+1))| := by
      have := abs_add_le (g (iter g 0 y t) (y (t+1)) - g (iter h 0 y t) (y (t+1)))
        (g (iter h 0 y t) (y (t+1)) - h (iter h 0 y t) (y (t+1)))
      simpa using this
    have e4 : L1 * |iter g 0 y t - iter h 0 y t| ≤ L1 * (supDist M g h / (1 - L1)) :=
      mul_le_mul_of_nonneg_left ih hL1
    have e5 : L1 * (supDist M g h / (1 - L1)) + supDist M g h = supDist M g h / (1 - L1) := by
      field_simp; ring
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383.main := by
  intro M L1 L2 m g h hM hL1 hL2 hL hm hg hh t y ynext
  have hL1' : L1 < 1 := by linarith
  have h1 : 0 < 1 - L1 := by linarith
  have ha := OMA.iter_mem M L1 L2 g hM hg y t
  have hb := OMA.iter_mem M L1 L2 h hM hh y t
  have hd := OMA.iter_diff M L1 L2 g h hM hL1 hL1' hg hh y t
  have hy : (0:ℝ) ≤ ynext := Nat.cast_nonneg _
  simp only [Set.mem_Icc] at ha hb
  have e : OMA.S_arxiv_2009_10383.f m g t y ynext - OMA.S_arxiv_2009_10383.f m h t y ynext =
      (OMA.S_arxiv_2009_10383.iter g 0 y t - OMA.S_arxiv_2009_10383.iter h 0 y t) *
      (2 * ynext - OMA.S_arxiv_2009_10383.iter g 0 y t - OMA.S_arxiv_2009_10383.iter h 0 y t) := by
    simp only [OMA.S_arxiv_2009_10383.f]; ring
  rw [e, abs_mul]
  have e2 : |2 * (ynext:ℝ) - OMA.S_arxiv_2009_10383.iter g 0 y t - OMA.S_arxiv_2009_10383.iter h 0 y t|
      ≤ 2 * ((ynext:ℝ) + M) := abs_le.2 ⟨by linarith [ha.2, hb.2], by linarith [ha.1, hb.1]⟩
  have e3 : 2 * ((ynext:ℝ) + M) / (1 - L1) * OMA.S_arxiv_2009_10383.supDist M g h =
      OMA.S_arxiv_2009_10383.supDist M g h / (1 - L1) * (2 * ((ynext:ℝ) + M)) := by ring
  rw [e3]
  exact mul_le_mul hd e2 (abs_nonneg _) (le_trans (abs_nonneg _) hd)
