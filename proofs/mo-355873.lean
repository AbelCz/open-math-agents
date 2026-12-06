import OMAStatements.S_mo_355873

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  have : FiniteDimensional K L := B.finite
  have hb : ∀ j, B.basis.coord i (B.basis j) = if j = i then 1 else 0 := by
    intro j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    try (by_cases h : j = i <;> simp [h, eq_comm])
  have hcont : Continuous (B.basis.coord i) := LinearMap.continuous_of_finiteDimensional _
  have hclosed : IsClosed ((B.basis.coord i).ker : Set L) := by
    have : ((B.basis.coord i).ker : Set L) = (B.basis.coord i) ⁻¹' {0} := by
      ext x; simp
    rw [this]; exact isClosed_singleton.preimage hcont
  have hne : ((B.basis.coord i).ker : Set L).Nonempty := ⟨0, by simp⟩
  have hnot : B.basis i ∉ ((B.basis.coord i).ker : Set L) := by
    rw [SetLike.mem_coe, LinearMap.mem_ker, hb i]; simp
  have hpos : 0 < Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L) :=
    (hclosed.notMem_iff_infDist_pos hne).1 hnot
  refine ⟨hpos, fun a => ?_⟩
  set d := Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L) with hd
  have hx : ∑ j, a j • B.gen ^ (j : ℕ) = ∑ j, a j • B.basis j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [B.basis_eq_pow]
  rw [hx]
  set x := ∑ j, a j • B.basis j with hxdef
  have hc : B.basis.coord i x = a i := by
    rw [hxdef, map_sum]
    simp only [map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  by_cases h0 : a i = 0
  · simp [h0]
  · have hz : x - a i • B.basis i ∈ ((B.basis.coord i).ker : Set L) := by
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hc, hb i]
      simp
    have hmem : -(a i)⁻¹ • (x - a i • B.basis i) ∈ ((B.basis.coord i).ker : Set L) := by
      simpa using Submodule.smul_mem _ (-(a i)⁻¹) hz
    have h1 := Metric.infDist_le_dist_of_mem (x := B.basis i) hmem
    have h2 : dist (B.basis i) (-(a i)⁻¹ • (x - a i • B.basis i)) = ‖x‖ / ‖a i‖ := by
      rw [dist_eq_norm]
      have : B.basis i - -(a i)⁻¹ • (x - a i • B.basis i) = (a i)⁻¹ • x := by
        rw [neg_smul, sub_neg_eq_add, smul_sub, smul_smul, inv_mul_cancel₀ h0, one_smul]
        abel
      rw [this, norm_smul, norm_inv]; field_simp
    rw [h2] at h1
    have hn : 0 < ‖a i‖ := norm_pos_iff.2 h0
    rw [le_div_iff₀ hn] at h1
    linarith
