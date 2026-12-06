import OMAStatements.S_mo_290664
open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_290664.main := by
  intro Ω _ P _ n X hX hInd hU t C row
  have hmeasX : Measurable (fun ω e => X e ω) := measurable_pi_lambda _ hX
  have hmap : P.map (fun ω e => X e ω) =
      (Measure.pi (fun _ : OMA.S_mo_290664.Edges n => (volume : Measure ℝ))).restrict
        (Set.univ.pi fun _ => Icc (0:ℝ) 1) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e => (hX e).aemeasurable)).1 hInd]
    simp_rw [hU]
    rw [Measure.restrict_pi_pi]
  have hCeq : C = Set.univ.pi fun _ => Icc (0:ℝ) 1 := by
    ext z; simp only [C, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
  have hoff : ∀ i j : Fin n, Measurable fun z : OMA.S_mo_290664.Edges n → ℝ => OMA.S_mo_290664.offDiag z i j := by
    intro i j
    unfold OMA.S_mo_290664.offDiag
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_pi_apply _
    · exact measurable_const
  have hrow : ∀ i, Measurable fun z : OMA.S_mo_290664.Edges n → ℝ => row z i := by
    intro i
    show Measurable fun z : OMA.S_mo_290664.Edges n → ℝ => 1 + ∑ j, OMA.S_mo_290664.offDiag z i j
    exact measurable_const.add (Finset.measurable_sum _ fun j _ => hoff i j)
  constructor
  · have hA : MeasurableSet {z : OMA.S_mo_290664.Edges n → ℝ | ∀ i, row z i ≤ t} := by
      have : {z : OMA.S_mo_290664.Edges n → ℝ | ∀ i, row z i ≤ t} = ⋂ i, {z | row z i ≤ t} := by
        ext z; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_le (hrow i) measurable_const
    have := Measure.map_apply (μ := P) hmeasX hA
    rw [hmap, Measure.restrict_apply hA, ← hCeq] at this
    exact this.symm
  · have hA : MeasurableSet {z : OMA.S_mo_290664.Edges n → ℝ | ∀ i, t ≤ row z i} := by
      have : {z : OMA.S_mo_290664.Edges n → ℝ | ∀ i, t ≤ row z i} = ⋂ i, {z | t ≤ row z i} := by
        ext z; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hrow i)
    have := Measure.map_apply (μ := P) hmeasX hA
    rw [hmap, Measure.restrict_apply hA, ← hCeq] at this
    exact this.symm
