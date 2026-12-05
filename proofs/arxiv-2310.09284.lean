import OMAStatements.S_arxiv_2310_09284

-- Problem: Scaling limit of multi-type invariant measures via the directed landscape
-- Upstream: formal-conjectures statements/arxiv-2310.09284.lean:0 (declaration OMA.S_arxiv_2310_09284.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory OMA.S_arxiv_2310_09284 in
theorem son16_P (m : ℕ) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (x : Fin m → Bool) :
    P m u {x} = ∏ i, ENNReal.ofReal (if x i then u else 1 - u) := by
  have : ({x} : Set (Fin m → Bool)) = Set.pi Set.univ (fun i => {x i}) := by
    ext y; simp [funext_iff]
  rw [this]
  unfold P
  haveI : IsFiniteMeasure (ber u) := ⟨by simp [ber]⟩
  rw [Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  cases h : x i <;> simp [ber, h]

open MeasureTheory OMA.S_arxiv_2310_09284 in
theorem son16_eq (m : ℕ) (u w : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    P m w = (P m u).withDensity (fun x => ENNReal.ofReal (dens m u w x)) := by
  apply Measure.ext_of_singleton
  intro x
  rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    son16_P m w hw0 hw1, son16_P m u hu0 hu1, smul_eq_mul]
  have hnn : ∀ y : ℝ, 0 < y → y < 1 → ∀ b : Bool, 0 ≤ (if b then y else 1 - y) := by
    intro y h0 h1 b; cases b <;> simp <;> linarith
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn w hw0 hw1 (x i)),
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn u hu0 hu1 (x i)),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => hnn u hu0 hu1 (x i)))]
  congr 1
  have h1u : (0:ℝ) < 1 - u := by linarith
  have h1w : (0:ℝ) < 1 - w := by linarith
  have key : ∀ b : Bool, (if b then w else 1 - w) =
      ((1 - w) / (1 - u)) * Real.exp ((Real.log (w / (1 - w)) - Real.log (u / (1 - u))) * (if b then (1:ℝ) else 0))
        * (if b then u else 1 - u) := by
    intro b
    cases b
    · simp; field_simp
    · simp only [if_true, mul_one]
      rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
      field_simp
  calc ∏ i, (if x i then w else 1 - w)
      = ∏ i, (((1 - w) / (1 - u)) * Real.exp ((Real.log (w / (1 - w)) - Real.log (u / (1 - u))) * (if x i then (1:ℝ) else 0))
        * (if x i then u else 1 - u)) := Finset.prod_congr rfl (fun i _ => key (x i))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum]
      unfold dens
      ring

open MeasureTheory OMA.S_arxiv_2310_09284 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09284.main := by
  intro m u w hu0 hu1 hw0 hw1
  refine ⟨son16_eq m u w hu0 hu1 hw0 hw1, ?_, ?_⟩
  · rw [son16_eq m u w hu0 hu1 hw0 hw1]
    exact withDensity_absolutelyContinuous _ _
  · conv_lhs => rw [son16_eq m w u hw0 hw1 hu0 hu1]
    exact withDensity_absolutelyContinuous _ _
