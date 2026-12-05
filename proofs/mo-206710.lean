import OMAStatements.S_mo_206710

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_206710.main := by
  intro Ω _ P _ n m X hlaw hind v ε δ hε hδ hv
  have hmeas : ∀ i j, AEMeasurable (X i j) P := fun i j =>
    aemeasurable_of_map_neZero (by rw [hlaw]; infer_instance)
  have hY : ∀ i j, HasSubgaussianMGF (fun ω => X i j ω * v j) ((v j) ^ 2).toNNReal P := by
    intro i j
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * v j)
      rw [← hlaw i j] at h1
      have h2 := (integrable_map_measure (by exact h1.1) (hmeas i j)).mp h1
      refine h2.congr (ae_of_all _ fun ω => ?_)
      simp only [Function.comp]
      ring_nf
    · have h3 : mgf (fun ω => X i j ω * v j) P t = mgf (X i j) P (t * v j) := by
        simp only [mgf]
        congr 1; ext ω; ring_nf
      rw [h3, mgf_gaussianReal (hlaw i j)]
      apply le_of_eq
      rw [Real.coe_toNNReal _ (sq_nonneg _)]
      simp only [NNReal.coe_one, zero_mul, zero_add]
      congr 1
      ring
  have hmono : ∀ {Z : Ω → ℝ} {c c' : NNReal}, HasSubgaussianMGF Z c P → c ≤ c' →
      HasSubgaussianMGF Z c' P := by
    intro Z c c' h hcc
    refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans ?_⟩
    apply Real.exp_le_exp.mpr
    have : (c : ℝ) ≤ c' := hcc
    nlinarith [sq_nonneg t]
  let c : NNReal := (ε ^ 2).toNNReal
  have hR : ∀ i, HasSubgaussianMGF (fun ω => ∑ j, X i j ω * v j) c P := by
    intro i
    have hindi : iIndepFun (fun j : Fin m => fun ω => X i j ω * v j) P := by
      have h1 := hind.precomp (g := fun j : Fin m => (i, j)) (fun a b h => by simpa using h)
      exact h1.comp (fun j x => x * v j) (fun j => measurable_id.mul_const _)
    have h2 := HasSubgaussianMGF.sum_of_iIndepFun hindi (s := Finset.univ)
      (c := fun j => ((v j) ^ 2).toNNReal) (fun j _ => hY i j)
    refine hmono h2 ?_
    rw [← NNReal.coe_le_coe]
    have hs : ∑ j, (v j) ^ 2 ≤ ε ^ 2 := by
      have := (Real.sqrt_le_iff.mp hv).2
      exact this
    rw [NNReal.coe_sum]
    simp only [Real.coe_toNNReal _ (sq_nonneg _)]
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    exact hs
  have htail : ∀ i (δ' : ℝ), 0 ≤ δ' →
      P.real {ω | δ' ≤ |∑ j, X i j ω * v j|} ≤ 2 * Real.exp (-δ' ^ 2 / (2 * ε ^ 2)) := by
    intro i δ' hδ'
    have e1 := (hR i).measure_ge_le hδ'
    have e2 := (hR i).neg.measure_ge_le hδ'
    have hc : ((c : NNReal) : ℝ) = ε ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
    rw [hc] at e1 e2
    have hsub : {ω | δ' ≤ |∑ j, X i j ω * v j|} ⊆
        {ω | δ' ≤ ∑ j, X i j ω * v j} ∪ {ω | δ' ≤ (-fun ω => ∑ j, X i j ω * v j) ω} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω
      rcases le_abs'.mp hω with h | h
      · right; simp only [Set.mem_setOf_eq, Pi.neg_apply]; linarith
      · left; exact h
    calc P.real {ω | δ' ≤ |∑ j, X i j ω * v j|}
        ≤ P.real ({ω | δ' ≤ ∑ j, X i j ω * v j} ∪
            {ω | δ' ≤ (-fun ω => ∑ j, X i j ω * v j) ω}) := measureReal_mono hsub
      _ ≤ _ := (measureReal_union_le _ _)
      _ ≤ _ := by linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : {ω | δ ≤ Real.sqrt (∑ i : Fin 0, (∑ j, X i j ω * v j) ^ 2)} = ∅ := by
      ext ω; simp; exact hδ
    rw [this]; simp
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
    set δ' : ℝ := δ / Real.sqrt n with hδ'
    have hδ'pos : 0 < δ' := div_pos hδ hsq
    have hδ'sq : δ' ^ 2 = δ ^ 2 / n := by
      rw [hδ', div_pow, Real.sq_sqrt hnpos.le]
    have hsub : {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)} ⊆
        ⋃ i : Fin n, {ω | δ' ≤ |∑ j, X i j ω * v j|} := by
      intro ω hω
      by_contra hno
      simp only [Set.mem_iUnion, not_exists, Set.mem_setOf_eq, not_le] at hno hω
      have hlt : ∑ i, (∑ j, X i j ω * v j) ^ 2 < δ ^ 2 := by
        calc ∑ i, (∑ j, X i j ω * v j) ^ 2 < ∑ _i : Fin n, δ' ^ 2 := by
              apply Finset.sum_lt_sum_of_nonempty
              · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              · intro i _
                have := hno i
                have h0 := abs_nonneg (∑ j, X i j ω * v j)
                nlinarith [sq_abs (∑ j, X i j ω * v j)]
          _ = δ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hδ'sq, nsmul_eq_mul]
              field_simp
      have := (Real.sqrt_lt' hδ).mpr hlt
      linarith
    calc P.real {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)}
        ≤ P.real (⋃ i : Fin n, {ω | δ' ≤ |∑ j, X i j ω * v j|}) := measureReal_mono hsub
      _ ≤ ∑ i : Fin n, P.real {ω | δ' ≤ |∑ j, X i j ω * v j|} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, 2 * Real.exp (-δ' ^ 2 / (2 * ε ^ 2)) :=
          Finset.sum_le_sum fun i _ => htail i δ' hδ'pos.le
      _ = 2 * n * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδ'sq]
          have : -(δ ^ 2 / n) / (2 * ε ^ 2) = -δ ^ 2 / (2 * n * ε ^ 2) := by
            field_simp
          rw [this]; ring
