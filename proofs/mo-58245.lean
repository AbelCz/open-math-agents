import OMAStatements.S_mo_58245

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_58245
open scoped Topology unitInterval

noncomputable def son52_tau (X : Type) [MeasurableSpace X] : TopologicalSpace (ProbabilityMeasure X) :=
  ⨅ s : {s : Set X // MeasurableSet s},
    TopologicalSpace.induced (fun μ : ProbabilityMeasure X => eventReading μ s.1) inferInstance

lemma son52_tendsto_iff {X : Type} [MeasurableSpace X] {α : Type*} (l : Filter α)
    (f : α → ProbabilityMeasure X) (μ : ProbabilityMeasure X) :
    @Tendsto _ _ f l (@nhds _ (son52_tau X) μ) ↔
      ∀ s : {s : Set X // MeasurableSet s},
        Tendsto (fun a => eventReading (f a) s.1) l (𝓝 (eventReading μ s.1)) := by
  unfold son52_tau
  rw [nhds_iInf, tendsto_iInf]
  refine forall_congr' fun s => ?_
  rw [nhds_induced, tendsto_comap_iff]
  rfl

lemma son52_ev_tt (q : I) (s : Set Bool) (hs : MeasurableSet s) (h1 : true ∈ s) (h2 : false ∈ s) :
    eventReading (binaryMeasure q) s = (1, false) := by
  have h := bernoulliMeasure_real_apply_of_mem_of_mem (x := true) (y := false) q hs h1 h2
  simp only [eventReading, binaryMeasure, ProbabilityMeasure.coe_mk]
  simp [h]

lemma son52_ev_tf (q : I) (s : Set Bool) (hs : MeasurableSet s) (h1 : true ∈ s) (h2 : false ∉ s) :
    eventReading (binaryMeasure q) s = ((q : ℝ), decide ((q : ℝ) = 0)) := by
  have h := bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) q hs h1 h2
  simp only [eventReading, binaryMeasure, ProbabilityMeasure.coe_mk]
  simp [h]

lemma son52_ev_ft (q : I) (s : Set Bool) (hs : MeasurableSet s) (h1 : true ∉ s) (h2 : false ∈ s) :
    eventReading (binaryMeasure q) s = (1 - (q : ℝ), decide (1 - (q : ℝ) = 0)) := by
  have h := bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) q hs h1 h2
  simp only [eventReading, binaryMeasure, ProbabilityMeasure.coe_mk]
  simp [h]

lemma son52_ev_ff (q : I) (s : Set Bool) (hs : MeasurableSet s) (h1 : true ∉ s) (h2 : false ∉ s) :
    eventReading (binaryMeasure q) s = (0, true) := by
  have h := bernoulliMeasure_real_apply_of_notMem_of_notMem (x := true) (y := false) q hs h1 h2
  simp only [eventReading, binaryMeasure, ProbabilityMeasure.coe_mk]
  simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_58245.main := by
  refine ⟨son52_tau, ?_, ?_, ?_⟩
  · intro X _ s hs
    have := iInf_le (fun s : {s : Set X // MeasurableSet s} =>
      TopologicalSpace.induced (fun μ : ProbabilityMeasure X => eventReading μ s.1) inferInstance)
      ⟨s, hs⟩
    exact continuous_iff_le_induced.2 this
  · intro a ha0 ha1
    show @Tendsto _ _ binaryMeasure (𝓝 a) (@nhds _ (son52_tau Bool) (binaryMeasure a))
    rw [son52_tendsto_iff]
    rintro ⟨s, hs⟩
    by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s
    · simp only [son52_ev_tt _ s hs h1 h2]; exact tendsto_const_nhds
    · simp only [son52_ev_tf _ s hs h1 h2]
      have hne : ∀ᶠ q : I in 𝓝 a, (q : ℝ) ≠ 0 :=
        (continuous_subtype_val.continuousAt (x := a)).eventually_ne (by exact_mod_cast ha0.ne')
      refine Tendsto.prodMk_nhds (continuous_subtype_val.continuousAt) ?_
      have : (fun q : I => decide ((q : ℝ) = 0)) =ᶠ[𝓝 a] fun _ => false := by
        filter_upwards [hne] with q hq using by simp [hq]
      refine (tendsto_congr' this).2 ?_
      have : decide ((a : ℝ) = 0) = false := by simp [ha0.ne']
      rw [this]; exact tendsto_const_nhds
    · simp only [son52_ev_ft _ s hs h1 h2]
      have hne : ∀ᶠ q : I in 𝓝 a, 1 - (q : ℝ) ≠ 0 :=
        ((continuous_const.sub continuous_subtype_val).continuousAt (x := a)).eventually_ne
          (sub_ne_zero.mpr ha1.ne')
      refine Tendsto.prodMk_nhds ((continuous_const.sub continuous_subtype_val).continuousAt) ?_
      have : (fun q : I => decide (1 - (q : ℝ) = 0)) =ᶠ[𝓝 a] fun _ => false := by
        filter_upwards [hne] with q hq using by simp [hq]
      refine (tendsto_congr' this).2 ?_
      have : decide (1 - (a : ℝ) = 0) = false := by simp; exact sub_ne_zero.mpr ha1.ne'
      rw [this]; exact tendsto_const_nhds
    · simp only [son52_ev_ff _ s hs h1 h2]; exact tendsto_const_nhds
  · intro p hp hpos h
    rw [son52_tendsto_iff] at h
    have hm : MeasurableSet ({true} : Set Bool) := MeasurableSet.singleton true
    have ht : true ∈ ({true} : Set Bool) := rfl
    have hf : false ∉ ({true} : Set Bool) := by simp
    have h1 := h ⟨{true}, hm⟩
    simp only [son52_ev_tf _ {true} hm ht hf] at h1
    have h2 : Tendsto (fun n => decide (((p n : I) : ℝ) = 0)) atTop (𝓝 true) := by
      simpa using (continuous_snd.tendsto _).comp h1
    rw [nhds_discrete] at h2
    obtain ⟨n, hn⟩ := (tendsto_pure.1 h2).exists
    have := hpos n
    simp at hn
    rw [hn] at this
    simp at this
