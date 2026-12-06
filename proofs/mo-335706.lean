import OMAStatements.S_mo_335706
theorem OMA.solution : type_of% @OMA.S_mo_335706.main := by
  classical
  intro k p hinj hp root hli B
  set Tset : Set (Finset (Fin k) → ℤ) := {c | c ≠ 0 ∧ ∀ s, |c s| ≤ (B : ℤ)} with hT
  have hfin : Tset.Finite := by
    have : (Set.pi Set.univ (fun _ : Finset (Fin k) => Set.Icc (-(B:ℤ)) B)).Finite :=
      Set.Finite.pi (fun _ => Set.finite_Icc _ _)
    refine this.subset ?_
    intro c hc
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro s
    exact abs_le.1 (hc.2 s)
  have hne : ∀ c ∈ Tset, OMA.S_mo_335706.boundedCombination c root ≠ 0 := by
    intro c hc h0
    apply hc.1
    have := (Fintype.linearIndependent_iff.1 hli) (fun s => (c s : ℚ)) (by
      have h2 : ∑ s, (c s : ℚ) • OMA.S_mo_335706.radicalProduct root s = 0 := by
        have : ∑ s, (c s : ℚ) • OMA.S_mo_335706.radicalProduct root s
            = OMA.S_mo_335706.boundedCombination c root := by
          unfold OMA.S_mo_335706.boundedCombination
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Rat.smul_def]; simp
        rw [this]; exact h0
      exact h2)
    funext s
    have := this s
    simpa using this
  have hmin : ∃ m : ℝ, 0 < m ∧ ∀ c ∈ Tset, m ≤ |OMA.S_mo_335706.boundedCombination c root| := by
    by_cases he : Tset = ∅
    · exact ⟨1, one_pos, by simp [he]⟩
    · have hf := hfin.toFinset
      have hnonempty : hfin.toFinset.Nonempty := by
        rw [Set.Finite.toFinset_nonempty]
        exact Set.nonempty_iff_ne_empty.2 he
      obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image hfin.toFinset
        (fun c => |OMA.S_mo_335706.boundedCombination c root|) hnonempty
      refine ⟨|OMA.S_mo_335706.boundedCombination c0 root|, ?_, ?_⟩
      · exact abs_pos.2 (hne c0 (hfin.mem_toFinset.1 hc0))
      · intro c hc
        exact hmin c (hfin.mem_toFinset.2 hc)
  obtain ⟨m, hm, hmc⟩ := hmin
  let G : (Fin k → ℝ) → ℝ := fun x =>
    ∑ s : Finset (Fin k), |OMA.S_mo_335706.radicalProduct x s - OMA.S_mo_335706.radicalProduct root s|
  have hGc : Continuous G := by
    show Continuous fun x : Fin k → ℝ => ∑ s : Finset (Fin k), |OMA.S_mo_335706.radicalProduct x s - OMA.S_mo_335706.radicalProduct root s|
    refine continuous_finsetSum _ fun s _ => ?_
    unfold OMA.S_mo_335706.radicalProduct
    fun_prop
  have hG0 : G root = 0 := by simp [G]
  have hca := Metric.continuousAt_iff.1 (hGc.continuousAt (x := root)) (m / (2 * ((B:ℝ) + 1))) (by positivity)
  obtain ⟨ε, hε, hεG⟩ := hca
  refine ⟨ε, m / 2, hε, by positivity, ?_⟩
  intro a ha c hc0 hcB
  have hcT : c ∈ Tset := ⟨hc0, hcB⟩
  have hx : dist (fun i => (a i : ℝ)) root < ε := by
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]; exact ha i
  have hG := hεG hx
  rw [Real.dist_eq, hG0, sub_zero] at hG
  have hGnn : 0 ≤ G (fun i => (a i : ℝ)) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_of_nonneg hGnn] at hG
  have hdiff : |OMA.S_mo_335706.boundedCombination c (fun i => (a i : ℝ)) -
      OMA.S_mo_335706.boundedCombination c root| ≤ ((B:ℝ) + 1) * G (fun i => (a i : ℝ)) := by
    unfold OMA.S_mo_335706.boundedCombination
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← mul_sub, abs_mul]
    have h1 : |(c s : ℝ)| ≤ (B:ℝ) + 1 := by
      have : |(c s : ℝ)| ≤ (B : ℝ) := by
        have := hcB s
        rw [← Int.cast_abs]
        exact_mod_cast this
      linarith
    have h2 : |OMA.S_mo_335706.radicalProduct (fun i => (a i : ℝ)) s - OMA.S_mo_335706.radicalProduct root s| ≥ 0 := abs_nonneg _
    exact mul_le_mul h1 le_rfl h2 (by positivity)
  have hlt : ((B:ℝ) + 1) * G (fun i => (a i : ℝ)) < m / 2 := by
    have hB1 : (0:ℝ) < (B:ℝ) + 1 := by positivity
    calc ((B:ℝ) + 1) * G (fun i => (a i : ℝ)) < ((B:ℝ) + 1) * (m / (2 * ((B:ℝ) + 1))) :=
          mul_lt_mul_of_pos_left hG hB1
      _ = m / 2 := by field_simp
  have hroot := hmc c hcT
  have := abs_sub_abs_le_abs_sub (OMA.S_mo_335706.boundedCombination c root)
    (OMA.S_mo_335706.boundedCombination c (fun i => (a i : ℝ)))
  rw [abs_sub_comm] at this
  show m / 2 ≤ |OMA.S_mo_335706.boundedCombination c (fun i => (a i : ℝ))|
  linarith
