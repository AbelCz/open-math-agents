import OMAStatements.S_mo_64417
import Mathlib
open OMA.S_mo_64417
open scoped InnerProductSpace

lemma nr_bound {n : ℕ} (A : Space n →L[ℂ] Space n) {z : ℂ} (hz : z ∈ numericalRange A) : ‖z‖ ≤ ‖A‖ := by
  obtain ⟨x, hx, rfl⟩ := hz
  calc ‖⟪x, A x⟫_ℂ‖ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
    _ = ‖A‖ := by rw [hx]; ring

theorem OMA.solution : type_of% @OMA.S_mo_64417.main := by
  intro n A l ⟨x, hx0, hx⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hmem : l ∈ numericalRange A := by
    refine ⟨(‖x‖⁻¹ : ℂ) • x, ?_, ?_⟩
    · rw [norm_smul]; simp [hxn.ne']
    · rw [map_smul, hx, smul_comm, inner_smul_left, inner_smul_right, inner_smul_right]
      have : ⟪x, x⟫_ℂ = ((‖x‖ : ℂ) ^ 2) := by rw [inner_self_eq_norm_sq_to_K]; simp
      rw [this]
      simp only [map_inv₀, Complex.conj_ofReal]
      have hc : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hxn.ne'
      field_simp
  have hl : ‖l‖ ≤ ‖A‖ := nr_bound A hmem
  have hr : 0 ≤ ‖A‖ - ‖l‖ := sub_nonneg.2 hl
  apply le_of_forall_pos_le_add
  intro ε hε
  -- direction
  obtain ⟨u, hu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖l + ((‖A‖ - ‖l‖ + ε : ℝ) : ℂ) * u‖ = ‖A‖ + ε := by
    by_cases h0 : l = 0
    · refine ⟨1, by simp, ?_⟩
      subst h0
      rw [zero_add, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_zero,
        abs_of_nonneg (by linarith [norm_nonneg A])]
      ring
    · refine ⟨l / (‖l‖ : ℂ), ?_, ?_⟩
      · rw [norm_div]; simp [h0]
      · have hlpos : 0 < ‖l‖ := norm_pos_iff.2 h0
        have hne : (‖l‖ : ℂ) ≠ 0 := by exact_mod_cast hlpos.ne'
        have : l + ((‖A‖ - ‖l‖ + ε : ℝ) : ℂ) * (l / (‖l‖ : ℂ)) = ((‖A‖ + ε) / ‖l‖ : ℝ) * l := by
          push_cast
          field_simp
          ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        field_simp
  set c : ℂ := l + ((‖A‖ - ‖l‖ + ε : ℝ) : ℂ) * u with hc
  have hcn : c ∉ numericalRange A := by
    intro h
    have := nr_bound A h
    rw [hc, hu.2] at this
    linarith
  have hseg : (segment ℝ l c ∩ frontier (numericalRange A)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpre := (convex_segment l c).isPreconnected
    have hl_int : l ∈ interior (numericalRange A) := by
      by_contra h
      have : l ∈ frontier (numericalRange A) := ⟨subset_closure hmem, h⟩
      exact (Set.eq_empty_iff_forall_notMem.1 hemp) l ⟨left_mem_segment ℝ l c, this⟩
    have hc_out : c ∈ (closure (numericalRange A))ᶜ := by
      intro h
      by_cases hci : c ∈ interior (numericalRange A)
      · exact hcn (interior_subset hci)
      · exact (Set.eq_empty_iff_forall_notMem.1 hemp) c ⟨right_mem_segment ℝ l c, ⟨h, hci⟩⟩
    have hsub : segment ℝ l c ⊆ interior (numericalRange A) ∪ (closure (numericalRange A))ᶜ := by
      intro z hz
      by_cases hzc : z ∈ closure (numericalRange A)
      · left
        by_contra hzi
        exact (Set.eq_empty_iff_forall_notMem.1 hemp) z ⟨hz, ⟨hzc, hzi⟩⟩
      · right; exact hzc
    obtain ⟨z, _, hz1, hz2⟩ := hpre (interior (numericalRange A)) (closure (numericalRange A))ᶜ
      isOpen_interior isClosed_closure.isOpen_compl hsub
      ⟨l, left_mem_segment ℝ l c, hl_int⟩ ⟨c, right_mem_segment ℝ l c, hc_out⟩
    exact hz2 (subset_closure (interior_subset hz1))
  obtain ⟨f, hfs, hff⟩ := hseg
  have hdist : dist l f ≤ dist l c := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hfs
    rw [dist_eq_norm, dist_eq_norm]
    have : l - (a • l + b • c) = b • (l - c) := by
      have : a = 1 - b := by linarith
      subst this; module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    have : b ≤ 1 := by linarith
    calc b * ‖l - c‖ ≤ 1 * ‖l - c‖ := by gcongr
      _ = _ := one_mul _
  have hdc : dist l c = ‖A‖ - ‖l‖ + ε := by
    have : l - c = -(((‖A‖ - ‖l‖ + ε : ℝ) : ℂ) * u) := by rw [hc]; ring
    rw [dist_eq_norm, this, norm_neg, norm_mul, Complex.norm_real, hu.1, mul_one, Real.norm_eq_abs]
    exact abs_of_pos (by linarith)
  calc Metric.infDist l (frontier (numericalRange A)) ≤ dist l f := Metric.infDist_le_dist_of_mem hff
    _ ≤ dist l c := hdist
    _ = ‖A‖ - ‖l‖ + ε := hdc
