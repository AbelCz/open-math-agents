import OMAStatements.S_arxiv_2302_10249

-- Problem: Faster high-accuracy log-concave sampling via algorithmic warm starts
-- Upstream: formal-conjectures statements/arxiv-2302.10249.lean:0 (declaration OMA.S_arxiv_2302_10249.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory
open scoped ENNReal
open OMA.S_arxiv_2302_10249

namespace Son71

lemma moment_pos {α : Type} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : ℝ) (hs : 0 < s) :
    renyiMoment s μ ν ≠ 0 := by
  unfold renyiMoment
  split_ifs with h
  · intro h0
    rw [lintegral_eq_zero_iff' (by fun_prop)] at h0
    have h1 : μ.rnDeriv ν =ᵐ[ν] 0 := by
      filter_upwards [h0] with x hx
      have hx' : (μ.rnDeriv ν x = 0 ∧ 0 < s) ∨ (μ.rnDeriv ν x = ∞ ∧ s < 0) := by
        simpa [ENNReal.rpow_eq_zero_iff] using hx
      rcases hx' with h | h
      · exact h.1
      · exact absurd h.2 (not_lt.2 hs.le)
    have h2 : μ Set.univ = 0 := by
      rw [← Measure.withDensity_rnDeriv_eq μ ν h, withDensity_congr_ae h1]; simp
    simp at h2
  · simp

lemma core {α : Type} [MeasurableSpace α] (μ ν π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (q l : ℝ) (hq : 1 < q) (hl : 0 < l) (hl1 : l < 1)
    (hμν : μ ≪ ν) (hνπ : ν ≪ π) :
    renyiMoment q μ π ≤ renyiMoment (q / l) μ ν ^ l * renyiMoment ((q - l) / (1 - l)) ν π ^ (1 - l) := by
  have hμπ : μ ≪ π := hμν.trans hνπ
  set f := μ.rnDeriv ν with hf
  set g := ν.rnDeriv π with hg
  have fm : Measurable f := Measure.measurable_rnDeriv _ _
  have gm : Measurable g := Measure.measurable_rnDeriv _ _
  have e1 : renyiMoment q μ π = ∫⁻ x, (f x * g x) ^ q ∂π := by
    unfold renyiMoment
    rw [if_pos hμπ]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := π) hμν] with x hx
    rw [← hx]; rfl
  have key : ∀ (h : α → ℝ≥0∞), AEMeasurable h π → ∫⁻ x, g x * h x ∂π = ∫⁻ x, h x ∂ν :=
    fun h hh => lintegral_rnDeriv_mul hνπ hh
  have e2 : ∫⁻ x, (f x * g x) ^ q ∂π = ∫⁻ x, g x * (f x ^ q * g x ^ (q - 1)) ∂π := by
    apply lintegral_congr
    intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
    have : g x ^ q = g x * g x ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith), ENNReal.rpow_one]
    rw [this]; ring
  have e3 : ∫⁻ x, g x * (f x ^ q * g x ^ (q - 1)) ∂π = ∫⁻ x, f x ^ q * g x ^ (q - 1) ∂ν :=
    key _ (by fun_prop)
  have hpq : (1 / l).HolderConjugate (1 / (1 - l)) :=
    Real.holderConjugate_one_div hl (by linarith) (by ring)
  have e4 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (f := fun x => f x ^ q)
    (g := fun x => g x ^ (q - 1)) (by fun_prop) (by fun_prop)
  have e5 : ∫⁻ x, (f x ^ q) ^ (1 / l) ∂ν = renyiMoment (q / l) μ ν := by
    unfold renyiMoment
    rw [if_pos hμν]
    apply lintegral_congr
    intro x
    rw [← ENNReal.rpow_mul]; congr 1; field_simp
  have e6 : ∫⁻ x, (g x ^ (q - 1)) ^ (1 / (1 - l)) ∂ν = renyiMoment ((q - l) / (1 - l)) ν π := by
    unfold renyiMoment
    rw [if_pos hνπ]
    rw [← key _ (by fun_prop)]
    apply lintegral_congr
    intro x
    rw [← ENNReal.rpow_mul]
    have h1l : (1 - l) ≠ 0 := by linarith
    have : (q - l) / (1 - l) = 1 + (q - 1) * (1 / (1 - l)) := by
      field_simp; ring
    rw [this, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by
      have : 0 < 1 - l := by linarith
      positivity [show 0 ≤ q - 1 by linarith]), ENNReal.rpow_one]
  rw [e1, e2, e3]
  simp only [Pi.mul_apply] at e4
  rw [e5, e6] at e4
  simpa [one_div, inv_inv] using e4


lemma renyi_ne_bot {α : Type} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : ℝ) (hs : 1 < s) :
    renyi s μ ν ≠ ⊥ := by
  unfold renyi
  have h1 : ENNReal.log (renyiMoment s μ ν) ≠ ⊥ := by
    simpa using moment_pos μ ν s (by linarith)
  have h2 : (0 : ℝ) < (s - 1)⁻¹ := inv_pos.2 (by linarith)
  generalize ENNReal.log (renyiMoment s μ ν) = x at h1
  induction x using EReal.rec with
  | bot => exact absurd rfl h1
  | top => rw [EReal.coe_mul_top_of_pos h2]; simp
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _


lemma renyi_top {α : Type} [MeasurableSpace α] (μ ν : Measure α) (s : ℝ) (hs : 1 < s)
    (h : renyiMoment s μ ν = ⊤) : renyi s μ ν = ⊤ := by
  unfold renyi
  rw [h, ENNReal.log_top]
  exact EReal.coe_mul_top_of_pos (inv_pos.2 (by linarith))

lemma moment_top {α : Type} [MeasurableSpace α] (μ ν : Measure α) (s : ℝ)
    (h : ¬ μ ≪ ν) : renyiMoment s μ ν = ⊤ := by
  unfold renyiMoment; rw [if_neg h]

lemma main_aux {α : Type} [MeasurableSpace α] (μ ν π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (q l : ℝ) (h1 : 1 < q) (hl : 0 < l) (hl1 : l < 1) :
    renyi q μ π ≤
      ((((q - l) / (q - 1)) : ℝ) : EReal) * renyi (q / l) μ ν +
        renyi ((q - l) / (1 - l)) ν π := by
  have hql : 1 < q / l := by rw [lt_div_iff₀ hl]; linarith
  have hr : 1 < (q - l) / (1 - l) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hc : 0 < (q - l) / (q - 1) := div_pos (by linarith) (by linarith)
  have hA := renyi_ne_bot μ ν (q / l) hql
  have hB := renyi_ne_bot ν π ((q - l) / (1 - l)) hr
  have hcA : ((((q - l) / (q - 1)) : ℝ) : EReal) * renyi (q / l) μ ν ≠ ⊥ := by
    generalize renyi (q / l) μ ν = x at hA
    induction x using EReal.rec with
    | bot => exact absurd rfl hA
    | top => rw [EReal.coe_mul_top_of_pos hc]; simp
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  by_cases hμν : μ ≪ ν
  swap
  · rw [renyi_top μ ν _ hql (moment_top μ ν _ hμν), EReal.coe_mul_top_of_pos hc,
      EReal.top_add_of_ne_bot hB]
    exact le_top
  by_cases hνπ : ν ≪ π
  swap
  · rw [renyi_top ν π _ hr (moment_top ν π _ hνπ), EReal.add_top_of_ne_bot hcA]
    exact le_top
  have hcore := core μ ν π q l h1 hl hl1 hμν hνπ
  by_cases hMA : renyiMoment (q / l) μ ν = ⊤
  · rw [renyi_top μ ν _ hql hMA, EReal.coe_mul_top_of_pos hc, EReal.top_add_of_ne_bot hB]
    exact le_top
  by_cases hMB : renyiMoment ((q - l) / (1 - l)) ν π = ⊤
  · rw [renyi_top ν π _ hr hMB, EReal.add_top_of_ne_bot hcA]
    exact le_top
  have hA0 := moment_pos μ ν (q / l) (by linarith)
  have hB0 := moment_pos ν π ((q - l) / (1 - l)) (by linarith)
  set MA := renyiMoment (q / l) μ ν
  set MB := renyiMoment ((q - l) / (1 - l)) ν π
  set Mq := renyiMoment q μ π
  by_cases hq0 : Mq = 0
  · unfold renyi
    have hq0' : renyiMoment q μ π = 0 := hq0
    rw [hq0']; simp only [ENNReal.log_zero]
    rw [EReal.coe_mul_bot_of_pos (inv_pos.2 (by linarith))]
    exact bot_le
  have hfin : MA ^ l * MB ^ (1 - l) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg hl.le hMA
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) hMB
  have hMq : Mq ≠ ⊤ := ne_top_of_le_ne_top hfin hcore
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ENNReal.log MA = a :=
    ⟨_, ENNReal.log_pos_real hA0 hMA⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ENNReal.log MB = b :=
    ⟨_, ENNReal.log_pos_real hB0 hMB⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ENNReal.log Mq = m :=
    ⟨_, ENNReal.log_pos_real hq0 hMq⟩
  have hlog : ENNReal.log Mq ≤ ENNReal.log (MA ^ l * MB ^ (1 - l)) :=
    ENNReal.log_le_log hcore
  rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_rpow, ha, hb, hm] at hlog
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hlog
  unfold renyi
  rw [ha, hb, hm]
  norm_cast
  have n1 : q - l ≠ 0 := by linarith
  have n2 : q - 1 ≠ 0 := by linarith
  have n3 : 1 - l ≠ 0 := by linarith
  have n4 : l ≠ 0 := hl.ne'
  have e1 : ((q - l) / (q - 1)) * ((q / l - 1)⁻¹ * a) = l / (q - 1) * a := by
    have : q / l - 1 = (q - l) / l := by field_simp
    rw [this]; field_simp
  have e2 : ((q - l) / (1 - l) - 1)⁻¹ * b = (1 - l) / (q - 1) * b := by
    have : (q - l) / (1 - l) - 1 = (q - 1) / (1 - l) := by field_simp; ring
    rw [this]; field_simp
  rw [e1, e2]
  have hq1 : 0 < q - 1 := by linarith
  calc (q - 1)⁻¹ * m ≤ (q - 1)⁻¹ * (l * a + (1 - l) * b) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hq1.le)
    _ = l / (q - 1) * a + (1 - l) / (q - 1) * b := by field_simp

end Son71

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10249.main := by
  intro α _ μ ν π _ _ _ q l h1 hl hl1
  exact Son71.main_aux μ ν π q l h1 hl hl1
