import OMAStatements.S_mo_261287

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d hd c roots weights _ hw hroot hrec hinit
  have key : ∀ k : ℕ, m k = ∑ i : Fin d, weights i * roots i ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < d
      · exact hinit ⟨k, hk⟩
      · obtain ⟨n, rfl⟩ : ∃ n, k = n + d := ⟨k - d, by omega⟩
        rw [hrec n]
        have h1 : ∀ j : Fin d, m (n + (j : ℕ)) = ∑ i : Fin d, weights i * roots i ^ (n + (j : ℕ)) :=
          fun j => ih _ (by omega)
        simp_rw [h1, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : roots i ^ (n + d) = ∑ j : Fin d, c j * roots i ^ (n + (j : ℕ)) := by
          rw [pow_add, hroot i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_add]; ring
        calc ∑ j : Fin d, c j * (weights i * roots i ^ (n + (j : ℕ)))
            = weights i * ∑ j : Fin d, c j * roots i ^ (n + (j : ℕ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = weights i * roots i ^ (n + d) := by rw [this]
  refine ⟨∑ i : Fin d, ENNReal.ofReal (weights i) • Measure.dirac (roots i), ?_, fun k => ?_⟩
  · refine ⟨?_⟩
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    refine ENNReal.sum_lt_top.mpr fun i _ => ?_
    simp
  · have hint : ∀ i : Fin d, Integrable (fun x : ℝ => x ^ k)
        (ENNReal.ofReal (weights i) • Measure.dirac (roots i)) := by
      intro i
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      exact integrable_dirac (by simp)
    refine ⟨integrable_finsetSum_measure.mpr (fun i _ => hint i), ?_⟩
    rw [integral_finsetSum_measure (fun i _ => hint i), key k]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac]
    simp [ENNReal.toReal_ofReal (hw i)]
