import OMAStatements.S_mo_203075
open OMA.S_mo_203075 Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_203075.main := by
  intro d V hV
  refine ⟨?_, ?_⟩
  · have hspan : affineSpan ℝ V = ⊤ := by
      by_contra hne
      have h0 : volume (affineSpan ℝ V : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
        Measure.addHaar_affineSubspace volume _ hne
      have : volume (convexHull ℝ V) = 0 :=
        measure_mono_null (convexHull_subset_affineSpan V) h0
      exact hV.ne' this
    obtain ⟨t, htV, htspan, htind⟩ := exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin d)) V
    refine ⟨t, htV, ⟨Subtype.val, htind, ?_⟩, rfl⟩
    show affineSpan ℝ (range ((↑) : t → EuclideanSpace ℝ (Fin d))) = ⊤
    rw [Subtype.range_coe, htspan, hspan]
  · intro ι _ b hb
    haveI : Nonempty ι := b.nonempty
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hS : 0 ≤ ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ :=
      Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have hpos : 0 < simplexRadius b := by
      unfold simplexRadius
      positivity
    refine ⟨hpos, ?_⟩
    refine Set.Subset.trans ?_ (convexHull_mono hb)
    rw [b.convexHull_eq_nonneg_coord]
    intro z hz i
    set c := Finset.univ.centroid ℝ b with hc
    have hci : b.coord i c = (Fintype.card ι : ℝ)⁻¹ := by
      rw [hc, Finset.centroid, b.coord_apply_combination_of_mem (Finset.mem_univ i)]
      · simp [Finset.centroidWeights_apply]
      · exact Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty
    have hz' : dist z c ≤ simplexRadius b := by simpa using hz
    have hzc : b.coord i z = b.coord i c + (b.coord i).linear (z - c) := by
      have : z = (z - c) +ᵥ c := by simp
      conv_lhs => rw [this]
      rw [AffineMap.map_vadd, vadd_eq_add, add_comm]
    have hlin : |(b.coord i).linear (z - c)| ≤
        ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ * ‖z - c‖ := by
      have := (LinearMap.toContinuousLinearMap (b.coord i).linear).le_opNorm (z - c)
      simpa using this
    have hnorm : ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ ≤
        ∑ j, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖ :=
      Finset.single_le_sum (f := fun j => ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    set S := ∑ j, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖ with hSdef
    set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hndef
    have hr : simplexRadius b = (n * (1 + S))⁻¹ := rfl
    have hzn : ‖z - c‖ ≤ (n * (1 + S))⁻¹ := by
      rw [← hr]; simpa [dist_eq_norm] using hz'
    have hbound : ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ * ‖z - c‖ ≤ n⁻¹ := by
      have h1 : ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ * ‖z - c‖ ≤
          S * (n * (1 + S))⁻¹ := by
        calc _ ≤ S * ‖z - c‖ := by gcongr
          _ ≤ S * (n * (1 + S))⁻¹ := by gcongr
      refine h1.trans ?_
      rw [mul_inv, ← mul_assoc, mul_comm S, mul_assoc]
      have : S * (1 + S)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
      calc n⁻¹ * (S * (1 + S)⁻¹) ≤ n⁻¹ * 1 := by gcongr
        _ = n⁻¹ := mul_one _
    rw [hzc, hci]
    have := (abs_le.1 (hlin.trans hbound)).1
    linarith
