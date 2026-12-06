import OMAStatements.S_arxiv_2506_20239

-- Problem: A model-based approach to density estimation in sup-norm
-- Upstream: formal-conjectures statements/arxiv-2506.20239.lean:0 (declaration OMA.S_arxiv_2506_20239.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2506_20239 MeasureTheory Set
open scoped ENNReal

theorem son70_scores_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (hf : MemLp f ∞ μ) (h : ℝ) (hh : 0 < h) :
    BddAbove (scores μ tests f h) := by
  refine ⟨lpNorm f ∞ μ, ?_⟩
  have hL : 0 ≤ lpNorm f ∞ μ := lpNorm_nonneg
  rintro r (rfl | ⟨C, -, hC, rfl⟩)
  · exact hL
  · have hae : ∀ᵐ x ∂μ, x ∈ C → ‖f x‖ ≤ lpNorm f ∞ μ := by
      filter_upwards [ae_le_lpNorm_exponent_top hf] with x hx _ using hx
    have h1 := norm_setIntegral_le_of_norm_le_const_ae' hC hae
    have hm : 0 ≤ μ.real C := measureReal_nonneg
    rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem son70_scores_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (hf : MemLp f ∞ μ) (h : ℝ) (hh : 0 < h) :
    0 ≤ sSup (scores μ tests f h) :=
  le_csSup (son70_scores_bdd μ tests f hf h hh) (Set.mem_insert _ _)

theorem son70_scores_anti {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (hf : MemLp f ∞ μ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    sSup (scores μ tests f b) ≤ sSup (scores μ tests f a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine csSup_le (⟨0, Set.mem_insert _ _⟩) ?_
  rintro s (rfl | ⟨C, hCt, hC, rfl⟩)
  · exact son70_scores_nonneg μ tests f hf a ha
  · refine le_trans ?_ (le_csSup (son70_scores_bdd μ tests f hf a ha)
      (Set.mem_insert_of_mem _ ⟨C, hCt, hC, rfl⟩))
    have hm : 0 ≤ μ.real C := measureReal_nonneg
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by linarith)

theorem son70_scores_scale {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (hf : MemLp f ∞ μ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (a / b) * sSup (scores μ tests f a) ≤ sSup (scores μ tests f b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hq : 0 < a / b := div_pos ha hb
  rw [← le_div_iff₀' hq]
  refine csSup_le (⟨0, Set.mem_insert _ _⟩) ?_
  rintro s (rfl | ⟨C, hCt, hC, rfl⟩)
  · exact le_trans (by positivity) (div_nonneg (son70_scores_nonneg μ tests f hf b hb) hq.le)
  · rw [le_div_iff₀' hq]
    refine le_trans ?_ (le_csSup (son70_scores_bdd μ tests f hf b hb)
      (Set.mem_insert_of_mem _ ⟨C, hCt, hC, rfl⟩))
    have hm : 0 ≤ μ.real C := measureReal_nonneg
    have hN : 0 ≤ ‖∫ x in C, f x ∂μ‖ := norm_nonneg _
    have e : a / b * (‖∫ x in C, f x ∂μ‖ / (μ.real C + a)) =
        (a * ‖∫ x in C, f x ∂μ‖) / (b * (μ.real C + a)) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by linarith)]
    have : a * (μ.real C + b) ≤ b * (μ.real C + a) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hN]

theorem son70_ratios_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h : ℝ) (hh : 0 < h) :
    BddBelow (ratios μ tests m h) := by
  refine ⟨0, ?_⟩
  rintro r (rfl | ⟨p, hp, q, hq, hpos, rfl⟩)
  · exact zero_le_one
  · exact div_nonneg (son70_scores_nonneg μ tests _ (p.2.2.sub q.2.2) h hh) hpos.le

theorem son70_kappa_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h : ℝ) (hh : 0 < h) :
    0 ≤ kappa μ tests m h := by
  refine le_csInf ⟨1, Set.mem_insert _ _⟩ ?_
  rintro r (rfl | ⟨p, hp, q, hq, hpos, rfl⟩)
  · exact zero_le_one
  · exact div_nonneg (son70_scores_nonneg μ tests _ (p.2.2.sub q.2.2) h hh) hpos.le

theorem son70_kappa_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h : ℝ) (hh : 0 < h) :
    kappa μ tests m h ≤ 1 :=
  csInf_le (son70_ratios_bdd μ tests m h hh) (Set.mem_insert _ _)

theorem son70_kappa_anti {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    kappa μ tests m b ≤ kappa μ tests m a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine le_csInf ⟨1, Set.mem_insert _ _⟩ ?_
  rintro r (rfl | ⟨p, hp, q, hq, hpos, rfl⟩)
  · exact son70_kappa_le_one μ tests m b hb
  · refine le_trans (csInf_le (son70_ratios_bdd μ tests m b hb)
      (Set.mem_insert_of_mem _ ⟨p, hp, q, hq, hpos, rfl⟩)) ?_
    exact div_le_div_of_nonneg_right (son70_scores_anti μ tests _ (p.2.2.sub q.2.2) a b ha hab) hpos.le

theorem son70_kappa_scale {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (a / b) * kappa μ tests m a ≤ kappa μ tests m b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hq : 0 < a / b := div_pos ha hb
  have hq1 : a / b ≤ 1 := (div_le_one hb).mpr hab
  refine le_csInf ⟨1, Set.mem_insert _ _⟩ ?_
  rintro r (rfl | ⟨p, hp, q, hq', hpos, rfl⟩)
  · calc (a / b) * kappa μ tests m a ≤ 1 * kappa μ tests m a :=
          mul_le_mul_of_nonneg_right hq1 (son70_kappa_nonneg μ tests m a ha)
      _ ≤ 1 := by rw [one_mul]; exact son70_kappa_le_one μ tests m a ha
  · have h1 : kappa μ tests m a ≤ sSup (scores μ tests (p.val - q.val) a) / lpNorm (p.val - q.val) ∞ μ :=
      csInf_le (son70_ratios_bdd μ tests m a ha) (Set.mem_insert_of_mem _ ⟨p, hp, q, hq', hpos, rfl⟩)
    calc (a / b) * kappa μ tests m a
        ≤ (a / b) * (sSup (scores μ tests (p.val - q.val) a) / lpNorm (p.val - q.val) ∞ μ) :=
          mul_le_mul_of_nonneg_left h1 hq.le
      _ = ((a / b) * sSup (scores μ tests (p.val - q.val) a)) / lpNorm (p.val - q.val) ∞ μ := by
          rw [mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_right
          (son70_scores_scale μ tests _ (p.2.2.sub q.2.2) a b ha hab) hpos.le

theorem son70_kappa_diff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |kappa μ tests m a - kappa μ tests m b| ≤ (1 - a / b) * kappa μ tests m a := by
  have h1 := son70_kappa_anti μ tests m a b ha hab
  have h2 := son70_kappa_scale μ tests m a b ha hab
  rw [abs_of_nonneg (by linarith)]
  nlinarith

theorem son70_kappa_lip {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    |kappa μ tests m a - kappa μ tests m b| ≤ |a - b| / b := by
  rcases le_total a b with hab | hab
  · have h := son70_kappa_diff μ tests m a b ha hab
    have hk0 := son70_kappa_nonneg μ tests m a ha
    have hk1 := son70_kappa_le_one μ tests m a ha
    have hq : 0 ≤ 1 - a / b := by
      have : a / b ≤ 1 := (div_le_one hb).mpr hab
      linarith
    have : (1 - a / b) * kappa μ tests m a ≤ 1 - a / b := by nlinarith
    refine le_trans h (le_trans this ?_)
    rw [abs_of_nonpos (by linarith), neg_sub, sub_div, div_self hb.ne']
  · have h := son70_kappa_diff μ tests m b a hb hab
    have hk0 := son70_kappa_nonneg μ tests m b hb
    have hk1 := son70_kappa_le_one μ tests m b hb
    have hq : 0 ≤ 1 - b / a := by
      have : b / a ≤ 1 := (div_le_one ha).mpr hab
      linarith
    have : (1 - b / a) * kappa μ tests m b ≤ 1 - b / a := by nlinarith
    rw [abs_sub_comm]
    refine le_trans h (le_trans this ?_)
    rw [abs_of_nonneg (by linarith)]
    have : 1 - b / a = (a - b) / a := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_left (by linarith) hb hab

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m _ κ
  have hκ : κ = kappa μ tests m := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact son70_kappa_anti μ tests m a b ha hab
  · intro h₀ h₀pos hk h hpos
    rcases le_total h₀ h with hle | hle
    · have := son70_kappa_scale μ tests m h₀ h h₀pos hle
      have hpos' : 0 < (h₀ / h) * kappa μ tests m h₀ := mul_pos (div_pos h₀pos hpos) hk
      exact lt_of_lt_of_le hpos' this
    · exact lt_of_lt_of_le hk (son70_kappa_anti μ tests m h h₀ hpos hle)
  · rw [Metric.continuousOn_iff]
    intro b hb ε hε
    have hb' : 0 < b := hb
    refine ⟨ε * b, mul_pos hε hb', ?_⟩
    intro a ha hab
    have ha' : 0 < a := ha
    rw [Real.dist_eq] at hab ⊢
    have := son70_kappa_lip μ tests m a b ha' hb'
    refine lt_of_le_of_lt this ?_
    rw [div_lt_iff₀ hb']
    exact hab
  · intro h₁ h1 h₂ h2
    rcases le_total h₁ h₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      have := son70_kappa_diff μ tests m h₁ h₂ h1 hle
      have hq : 0 ≤ 1 - h₁ / h₂ := by
        have : h₁ / h₂ ≤ 1 := (div_le_one h2).mpr hle
        linarith
      rwa [abs_of_nonneg hq]
    · rw [min_eq_right hle, max_eq_left hle, abs_sub_comm]
      have := son70_kappa_diff μ tests m h₂ h₁ h2 hle
      have hq : 0 ≤ 1 - h₂ / h₁ := by
        have : h₂ / h₁ ≤ 1 := (div_le_one h1).mpr hle
        linarith
      rwa [abs_of_nonneg hq]
