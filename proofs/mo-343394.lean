import OMAStatements.S_mo_343394

open OMA.S_mo_343394

def son18N : Mat 2 := Matrix.of ![![0, 1], ![0, 0]]

lemma son18_N2 : son18N * son18N = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [son18N, Matrix.mul_apply, Fin.sum_univ_two]

lemma son18_N0 : son18N ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [son18N] at this

lemma son18_ns (t : ℝ) (ht : t ≠ 0) :
    ¬ IsSemisimpleRing (generated (![(1 : Mat 2), t • son18N])) := by
  intro hs
  have hcomm : ∀ a ∈ Set.range (![(1 : Mat 2), t • son18N]), ∀ b ∈ Set.range (![(1 : Mat 2), t • son18N]), a * b = b * a := by
    rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;> simp
  letI : CommRing (generated (![(1 : Mat 2), t • son18N])) := Algebra.adjoinCommRingOfComm ℝ hcomm
  have hred : IsReduced (generated (![(1 : Mat 2), t • son18N])) := by
    have : IsSemisimpleRing (generated (![(1 : Mat 2), t • son18N])) := hs
    refine ⟨fun x ⟨n, eq⟩ => ?_⟩
    exact (IsSemisimpleRing.jacobson_eq_bot _).le <| Ideal.mem_sInf.mpr
      fun I hI => (Ideal.isMaximal_def.mpr hI).isPrime.mem_of_pow_mem n (eq ▸ I.zero_mem)
  have hmem : t • son18N ∈ generated (![(1 : Mat 2), t • son18N]) :=
    Algebra.subset_adjoin ⟨1, rfl⟩
  have h0 : (⟨t • son18N, hmem⟩ : generated (![(1 : Mat 2), t • son18N])) ^ 2 = 0 := by
    apply Subtype.ext
    simp [pow_two, smul_mul_smul_comm, son18_N2]
  have := pow_eq_zero_iff (two_ne_zero) |>.mp h0
  have h1 := congrArg Subtype.val this
  simp at h1
  rcases h1 with h1 | h1
  · exact ht h1
  · exact son18_N0 h1

lemma son18_ss : IsSemisimpleRing (generated (![(1 : Mat 2), 0])) := by
  have hq : generated (![(1 : Mat 2), 0]) = ⊥ := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · exact bot_le
  rw [hq]
  exact (Algebra.botEquiv ℝ (Mat 2)).toRingEquiv.symm.isSemisimpleRing

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343394.main) := by
  intro h
  letI : NormedAddCommGroup (Mat 2) := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℝ (Mat 2) := Matrix.linftyOpNormedSpace
  have key : ∀ t : ℝ, t ≠ 0 → admissible (![(1 : Mat 2), 0]) (![0, t • son18N]) := by
    intro t ht
    unfold admissible
    have : (![(1 : Mat 2), 0] + ![0, t • son18N] : Tuple 2) = ![1, t • son18N] := by
      ext i; fin_cases i <;> simp
    rw [this]
    exact son18_ns t ht
  obtain ⟨E, hE, hmin⟩ := h 2 ![(1 : Mat 2), 0]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [Commute, SemiconjBy])
    son18_ss (normSeminorm ℝ (Tuple 2)) (fun v hv => norm_eq_zero.mp hv)
    ⟨_, key 1 one_ne_zero⟩
  have hbound : ∀ t : ℝ, t ≠ 0 → ‖E‖ ≤ |t| * ‖(![0, son18N] : Tuple 2)‖ := by
    intro t ht
    have := hmin _ (key t ht)
    have e : (![0, t • son18N] : Tuple 2) = t • ![0, son18N] := by
      ext i; fin_cases i <;> simp
    rw [e] at this
    change ‖E‖ ≤ ‖t • (![0, son18N] : Tuple 2)‖ at this
    rw [norm_smul, Real.norm_eq_abs] at this
    exact this
  have hE0 : E = 0 := by
    by_contra hne
    have hpos : 0 < ‖E‖ := norm_pos_iff.mpr hne
    set c := ‖(![0, son18N] : Tuple 2)‖ with hc
    have hc0 : 0 ≤ c := norm_nonneg _
    have ht : ‖E‖ / (c + 1) ≠ 0 := by positivity
    have := hbound _ ht
    rw [abs_of_pos (by positivity)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    nlinarith
  apply hE
  rw [hE0]
  have : (![(1 : Mat 2), 0] + 0 : Tuple 2) = ![1, 0] := by simp
  rw [this]
  exact son18_ss
