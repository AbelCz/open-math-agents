import OMAStatements.S_arxiv_2208_11795

-- Problem: Harmonic balls in Liouville quantum gravity
-- Upstream: formal-conjectures statements/arxiv-2208.11795.lean:0 (declaration OMA.S_arxiv_2208_11795.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma OMA.fab_sub {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [μ.IsOpenPosMeasure] (U V : Set X) (hU : interior (closure U) = U)
    (hV : interior (closure V) = V) (h : μ (U \ V) = 0) : U ⊆ V := by
  have hUo : IsOpen U := by rw [← hU]; exact isOpen_interior
  have ho : IsOpen (U \ closure V) := hUo.sdiff isClosed_closure
  have hz : μ (U \ closure V) = 0 :=
    MeasureTheory.measure_mono_null (Set.diff_subset_diff_right subset_closure) h
  have he : U \ closure V = ∅ := (ho.measure_eq_zero_iff μ).mp hz
  have hsub : U ⊆ closure V := Set.diff_eq_empty.mp he
  rw [← hV]
  exact interior_maximal hsub hUo

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV h1 h2
  exact Set.Subset.antisymm (OMA.fab_sub μ U V hU hV h1) (OMA.fab_sub μ V U hV hU h2)
