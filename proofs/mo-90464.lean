import OMAStatements.S_mo_90464

open Set MeasureTheory OMA.S_mo_90464
open scoped ENNReal

noncomputable def son18b (x : ℝ) : Bool := if x = 1 / 2 then true else threshold x

lemma son18_b_meas : Measurable son18b := by
  unfold son18b threshold
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma son18_closer_valid : ValidSelector closer := by
  refine ⟨?_, ?_, ?_⟩
  · unfold closer
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)
  · intro p; unfold closer
    split_ifs
    · rcases max_choice p.1 p.2 with h | h <;> simp [h]
    · rcases min_choice p.1 p.2 with h | h <;> simp [h]
  · intro p; unfold closer
    simp [Prod.swap, add_comm, max_comm, min_comm]

instance son18_fin : IsFiniteMeasure draw := by unfold draw; infer_instance

lemma son18_draw (s : Set ℝ) (hs : MeasurableSet s) : draw s = volume (s ∩ Icc 0 1) := by
  unfold draw; rw [Measure.restrict_apply hs]

lemma son18_lower (a : ℝ × ℝ → ℝ) (ha : ValidSelector a) :
    ENNReal.ofReal (1 / 2) ≤ winningProbability a son18b := by
  have hR1 : MeasurableSet ((Ico (0:ℝ) (1/2)) ×ˢ (Ioc (1/2:ℝ) 1)) :=
    measurableSet_Ico.prod measurableSet_Ioc
  have hR2 : MeasurableSet ((Ioc (1/2:ℝ) 1) ×ˢ (Ico (0:ℝ) (1/2))) :=
    measurableSet_Ioc.prod measurableSet_Ico
  have hdis : Disjoint ((Ico (0:ℝ) (1/2)) ×ˢ (Ioc (1/2:ℝ) 1)) ((Ioc (1/2:ℝ) 1) ×ˢ (Ico (0:ℝ) (1/2))) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [mem_prod, mem_Ico, mem_Ioc] at h1 h2
    linarith [h1.1.2, h2.1.1]
  have hsub : ((Ico (0:ℝ) (1/2)) ×ˢ (Ioc (1/2:ℝ) 1)) ∪ ((Ioc (1/2:ℝ) 1) ×ˢ (Ico (0:ℝ) (1/2))) ⊆
      {p : ℝ × ℝ | (a p = p.1 ∧ CorrectGuess son18b p.1 p.2) ∨
        (a p = p.2 ∧ CorrectGuess son18b p.2 p.1)} := by
    rintro ⟨x, y⟩ (h | h)
    · simp only [mem_prod, mem_Ico, mem_Ioc] at h
      have hx : son18b x = false := by
        unfold son18b threshold
        rw [if_neg (by linarith [h.1.2]), if_neg (by linarith [h.1.2])]
      have hy : son18b y = true := by
        unfold son18b threshold
        rw [if_neg (by linarith [h.2.1]), if_pos (by linarith [h.2.1])]
      rcases ha.2.1 (x, y) with h1 | h1
      · left; refine ⟨h1, ?_⟩; unfold CorrectGuess; exact Or.inr ⟨hx, by linarith [h.1.2, h.2.1]⟩
      · right; refine ⟨h1, ?_⟩; unfold CorrectGuess; exact Or.inl ⟨hy, by linarith [h.1.2, h.2.1]⟩
    · simp only [mem_prod, mem_Ico, mem_Ioc] at h
      have hy : son18b y = false := by
        unfold son18b threshold
        rw [if_neg (by linarith [h.2.2]), if_neg (by linarith [h.2.2])]
      have hx : son18b x = true := by
        unfold son18b threshold
        rw [if_neg (by linarith [h.1.1]), if_pos (by linarith [h.1.1])]
      rcases ha.2.1 (x, y) with h1 | h1
      · left; refine ⟨h1, ?_⟩; unfold CorrectGuess; exact Or.inl ⟨hx, by linarith [h.1.1, h.2.2]⟩
      · right; refine ⟨h1, ?_⟩; unfold CorrectGuess; exact Or.inr ⟨hy, by linarith [h.1.1, h.2.2]⟩
  have hdr1 : draw (Ico (0:ℝ) (1/2)) = ENNReal.ofReal (1/2) := by
    rw [son18_draw _ measurableSet_Ico, inter_eq_left.mpr (by intro z hz; exact ⟨hz.1, by linarith [hz.2]⟩)]
    simp
  have hdr2 : draw (Ioc (1/2:ℝ) 1) = ENNReal.ofReal (1/2) := by
    rw [son18_draw _ measurableSet_Ioc, inter_eq_left.mpr (by intro z hz; exact ⟨by linarith [hz.1], hz.2⟩)]
    rw [Real.volume_Ioc]; congr 1; norm_num
  calc ENNReal.ofReal (1 / 2)
      = (draw.prod draw) (((Ico (0:ℝ) (1/2)) ×ˢ (Ioc (1/2:ℝ) 1)) ∪ ((Ioc (1/2:ℝ) 1) ×ˢ (Ico (0:ℝ) (1/2)))) := by
        rw [measure_union hdis hR2, Measure.prod_prod, Measure.prod_prod, hdr1, hdr2,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
    _ ≤ _ := measure_mono hsub

lemma son18_closer_eq (x y : ℝ) :
    closer (x, y) = x ↔ (x + y ≤ 1 ∧ y ≤ x) ∨ (1 < x + y ∧ x ≤ y) := by
  unfold closer
  by_cases h : x + y ≤ 1
  · rw [if_pos h, max_eq_left_iff]
    constructor
    · intro h2; exact Or.inl ⟨h, h2⟩
    · rintro (h2 | h2)
      · exact h2.2
      · exact absurd h2.1 (not_lt.mpr h)
  · rw [if_neg h, min_eq_left_iff]
    constructor
    · intro h2; exact Or.inr ⟨not_le.mp h, h2⟩
    · rintro (h2 | h2)
      · exact absurd h2.1 h
      · exact h2.2

def son18S1 (b : ℝ → Bool) : Set (ℝ × ℝ) := {p | closer p = p.1 ∧ CorrectGuess b p.1 p.2}

lemma son18_cg_true (b : ℝ → Bool) (x y : ℝ) (hb : b x = true) : CorrectGuess b x y ↔ y < x := by
  unfold CorrectGuess; simp [hb]

lemma son18_cg_false (b : ℝ → Bool) (x y : ℝ) (hb : b x = false) : CorrectGuess b x y ↔ x < y := by
  unfold CorrectGuess; simp [hb]

lemma son18_sec (b : ℝ → Bool) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    draw {y | (x, y) ∈ son18S1 b} = ENNReal.ofReal (min x (1 - x)) := by
  unfold draw
  rw [Measure.restrict_apply' measurableSet_Icc]
  obtain ⟨hx0, hx1⟩ := hx
  have key : ∀ y, (x, y) ∈ son18S1 b ↔ (closer (x, y) = x ∧ CorrectGuess b x y) := fun y => Iff.rfl
  by_cases hb : b x = true
  · by_cases hh : 1 / 2 < x
    · have : {y | (x, y) ∈ son18S1 b} ∩ Icc 0 1 = Icc 0 (1 - x) := by
        ext y
        simp only [mem_inter_iff, mem_setOf_eq, mem_Icc]
        rw [key y, son18_closer_eq, son18_cg_true b x y hb]
        constructor
        · rintro ⟨⟨(h1 | h1), h2⟩, h3, h4⟩
          · exact ⟨h3, by linarith [h1.1]⟩
          · linarith [h1.2]
        · rintro ⟨h3, h4⟩
          exact ⟨⟨Or.inl ⟨by linarith, by linarith⟩, by linarith⟩, h3, by linarith⟩
      rw [this, Real.volume_Icc, min_eq_right (by linarith)]
      congr 1; ring
    · have : {y | (x, y) ∈ son18S1 b} ∩ Icc 0 1 = Ico 0 x := by
        ext y
        simp only [mem_inter_iff, mem_setOf_eq, mem_Icc, mem_Ico]
        rw [key y, son18_closer_eq, son18_cg_true b x y hb]
        constructor
        · rintro ⟨⟨(h1 | h1), h2⟩, h3, h4⟩
          · exact ⟨h3, h2⟩
          · linarith [h1.2]
        · rintro ⟨h3, h4⟩
          exact ⟨⟨Or.inl ⟨by linarith [not_lt.mp hh], by linarith⟩, h4⟩, h3, by linarith [not_lt.mp hh]⟩
      rw [this, Real.volume_Ico, min_eq_left (by linarith [not_lt.mp hh])]
      congr 1; ring
  · have hb' : b x = false := by simpa using hb
    by_cases hh : 1 / 2 < x
    · have : {y | (x, y) ∈ son18S1 b} ∩ Icc 0 1 = Ioc x 1 := by
        ext y
        simp only [mem_inter_iff, mem_setOf_eq, mem_Icc, mem_Ioc]
        rw [key y, son18_closer_eq, son18_cg_false b x y hb']
        constructor
        · rintro ⟨⟨(h1 | h1), h2⟩, h3, h4⟩
          · linarith [h1.2]
          · exact ⟨h2, h4⟩
        · rintro ⟨h3, h4⟩
          exact ⟨⟨Or.inr ⟨by linarith, by linarith⟩, h3⟩, by linarith, h4⟩
      rw [this, Real.volume_Ioc, min_eq_right (by linarith)]
    · have : {y | (x, y) ∈ son18S1 b} ∩ Icc 0 1 = Ioc (1 - x) 1 := by
        ext y
        simp only [mem_inter_iff, mem_setOf_eq, mem_Icc, mem_Ioc]
        rw [key y, son18_closer_eq, son18_cg_false b x y hb']
        constructor
        · rintro ⟨⟨(h1 | h1), h2⟩, h3, h4⟩
          · linarith [h1.1, not_lt.mp hh]
          · exact ⟨by linarith [h1.1], h4⟩
        · rintro ⟨h3, h4⟩
          exact ⟨⟨Or.inr ⟨by linarith, by linarith [not_lt.mp hh]⟩, by linarith [not_lt.mp hh]⟩, by linarith [not_lt.mp hh], h4⟩
      rw [this, Real.volume_Ioc, min_eq_left (by linarith [not_lt.mp hh])]
      congr 1; ring

lemma son18_S1_meas (b : ℝ → Bool) (hb : Measurable b) : MeasurableSet (son18S1 b) := by
  have hc : Measurable closer := son18_closer_valid.1
  have h1 : MeasurableSet {p : ℝ × ℝ | closer p = p.1} := measurableSet_eq_fun hc measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | b p.1 = true} :=
    (hb.comp measurable_fst) (measurableSet_singleton true)
  have h3 : MeasurableSet {p : ℝ × ℝ | b p.1 = false} :=
    (hb.comp measurable_fst) (measurableSet_singleton false)
  have h4 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have h5 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have : son18S1 b = {p : ℝ × ℝ | closer p = p.1} ∩
      (({p : ℝ × ℝ | b p.1 = true} ∩ {p : ℝ × ℝ | p.2 < p.1}) ∪
        ({p : ℝ × ℝ | b p.1 = false} ∩ {p : ℝ × ℝ | p.1 < p.2})) := rfl
  rw [this]
  exact h1.inter ((h2.inter h4).union (h3.inter h5))

lemma son18_int : ∫ x in (0:ℝ)..1, min x (1 - x) = 1 / 4 := by
  have hc : Continuous fun x : ℝ => min x (1 - x) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ x in (0:ℝ)..(1/2), min x (1 - x) = ∫ x in (0:ℝ)..(1/2), x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact min_eq_left (by linarith [hx.2])
  have e2 : ∫ x in (1/2:ℝ)..1, min x (1 - x) = ∫ x in (1/2:ℝ)..1, (1 - x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact min_eq_right (by linarith [hx.1])
  rw [e1, e2, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp
  norm_num

lemma son18_S1_measure (b : ℝ → Bool) (hb : Measurable b) :
    (draw.prod draw) (son18S1 b) = ENNReal.ofReal (1 / 4) := by
  rw [Measure.prod_apply (son18_S1_meas b hb)]
  have : ∀ x ∈ Icc (0:ℝ) 1, draw (Prod.mk x ⁻¹' son18S1 b) = ENNReal.ofReal (min x (1 - x)) :=
    fun x hx => son18_sec b x hx
  unfold draw at *
  rw [setLIntegral_congr_fun measurableSet_Icc this]
  have hint : IntegrableOn (fun x : ℝ => min x (1 - x)) (Icc 0 1) := by
    apply Continuous.integrableOn_Icc; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    exact son18_int
  · refine ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => ?_)
    show (0:ℝ) ≤ min x (1 - x)
    exact le_min hx.1 (by linarith [hx.2])

lemma son18_upper (b : ℝ → Bool) (hb : Measurable b) :
    winningProbability closer b ≤ ENNReal.ofReal (1 / 2) := by
  have hS1 := son18_S1_meas b hb
  have hsw : {p : ℝ × ℝ | closer p = p.2 ∧ CorrectGuess b p.2 p.1} = Prod.swap ⁻¹' son18S1 b := by
    ext p
    have := son18_closer_valid.2.2 p
    simp only [mem_setOf_eq, mem_preimage, son18S1, Prod.fst_swap, Prod.snd_swap, this]
  have hset : {p : ℝ × ℝ | (closer p = p.1 ∧ CorrectGuess b p.1 p.2) ∨
      (closer p = p.2 ∧ CorrectGuess b p.2 p.1)} = son18S1 b ∪ Prod.swap ⁻¹' son18S1 b := by
    rw [← hsw]; rfl
  unfold winningProbability
  rw [hset]
  calc (draw.prod draw) (son18S1 b ∪ Prod.swap ⁻¹' son18S1 b)
      ≤ (draw.prod draw) (son18S1 b) + (draw.prod draw) (Prod.swap ⁻¹' son18S1 b) := measure_union_le _ _
    _ = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by
        rw [(Measure.measurePreserving_swap (μ := draw) (ν := draw)).measure_preimage hS1.nullMeasurableSet,
          son18_S1_measure b hb]
    _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_90464.main := by
  refine ⟨closer, son18b, ⟨son18_closer_valid, son18_b_meas, ?_, ?_⟩, Or.inr ⟨1 / 2, ?_, ?_⟩⟩
  · intro a' ha'
    exact (son18_upper _ son18_b_meas).trans (son18_lower a' ha')
  · intro b' hb'
    exact (son18_upper b' hb').trans (son18_lower closer son18_closer_valid)
  · exact ⟨by norm_num, by norm_num⟩
  · simp [son18b, threshold]
