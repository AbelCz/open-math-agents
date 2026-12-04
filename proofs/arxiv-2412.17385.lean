import OMAStatements.S_arxiv_2412_17385

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := by
  intro L _ _ K _ x y a b himm hx hy hd
  have hclosed : IsClosed (K : Set L) :=
    (completeSpace_coe_iff_isComplete.1 (inferInstance : CompleteSpace K)).isClosed
  have hne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hdx : 0 < Metric.infDist x (K : Set L) := (hclosed.notMem_iff_infDist_pos hne).1 hx
  have hdy0 : 0 ≤ Metric.infDist y (K : Set L) := Metric.infDist_nonneg
  -- the distance from y to K is never attained
  have hstrict : ∀ k ∈ K, Metric.infDist y (K : Set L) < ‖y - k‖ := by
    intro k hk
    have hw : y - k ≠ 0 := fun h => hy (by rw [sub_eq_zero.1 h]; exact hk)
    obtain ⟨k', hk'⟩ := himm (y - k) hw
    have h1 : Metric.infDist y (K : Set L) ≤ dist y (k + (k' : L)) :=
      Metric.infDist_le_dist_of_mem (K.add_mem hk k'.2)
    rw [dist_eq_norm] at h1
    have : y - (k + (k' : L)) = y - k - (k' : L) := by ring
    rw [this] at h1
    linarith
  set z : L := y - ((a : L) * x + b) with hz
  have hzle : ‖z‖ ≤ Metric.infDist y (K : Set L) := by rw [hz, ← dist_eq_norm]; exact hd
  -- part 1
  have h1 : ∀ k' ∈ K, Metric.infDist y (K : Set L) < ‖(a : L)‖ * ‖x - k'‖ := by
    intro k' hk'
    have hmem : (a : L) * k' + b ∈ K := K.add_mem (K.mul_mem a.2 hk') b.2
    have h2 := hstrict _ hmem
    have e : y - ((a : L) * k' + b) = (a : L) * (x - k') + z := by rw [hz]; ring
    rw [e] at h2
    have h3 := IsUltrametricDist.norm_add_le_max ((a : L) * (x - k')) z
    rw [← norm_mul]
    rcases le_max_iff.1 h3 with h4 | h4
    · linarith
    · linarith
  have ha0 : (a : L) ≠ 0 := by
    intro h
    have := h1 0 K.zero_mem
    rw [h] at this
    simp at this
    linarith
  have hapos : 0 < ‖(a : L)‖ := norm_pos_iff.2 ha0
  have hle1 : Metric.infDist y (K : Set L) ≤ ‖(a : L)‖ * Metric.infDist x (K : Set L) := by
    have : Metric.infDist y (K : Set L) / ‖(a : L)‖ ≤ Metric.infDist x (K : Set L) := by
      rw [Metric.le_infDist hne]
      intro k' hk'
      rw [dist_eq_norm, div_le_iff₀ hapos]
      have := h1 k' hk'
      linarith
    rw [div_le_iff₀ hapos] at this
    linarith
  have hle2 : ‖(a : L)‖ * Metric.infDist x (K : Set L) ≤ Metric.infDist y (K : Set L) := by
    rw [Metric.le_infDist hne]
    intro k hk
    rw [dist_eq_norm]
    have hmem : (a : L)⁻¹ * (k - b) ∈ K := K.mul_mem (K.inv_mem a.2) (K.sub_mem hk b.2)
    have hx1 : Metric.infDist x (K : Set L) ≤ ‖x - (a : L)⁻¹ * (k - b)‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hmem
    have e : (a : L) * (x - (a : L)⁻¹ * (k - b)) = (y - k) - z := by
      rw [hz]; field_simp; ring
    have hx2 : ‖(a : L)‖ * Metric.infDist x (K : Set L) ≤ ‖(a : L) * (x - (a : L)⁻¹ * (k - b))‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx1 hapos.le
    have h3 := IsUltrametricDist.norm_add_le_max (y - k) (-z)
    rw [norm_neg, ← sub_eq_add_neg, ← e] at h3
    have h5 := (hstrict k hk).le
    rcases le_max_iff.1 h3 with h4 | h4
    · linarith
    · linarith
  rw [eq_div_iff hdx.ne']
  linarith
