import OMAStatements.S_mo_163062

open OMA.S_mo_163062

lemma key163 (a : ℝ) (b v : ℝ × ℝ) (q₁₁ q₁₂ q₂₂ t : ℝ) (ht : 0 ≤ t) :
    a + linearTerm b (t • v) + quadraticTerm q₁₁ q₁₂ q₂₂ (t • v) - Real.sqrt (squaredLength (t • v))
    = a - t * (Real.sqrt (squaredLength v) - linearTerm b v) + t ^ 2 * quadraticTerm q₁₁ q₁₂ q₂₂ v := by
  have h1 : squaredLength (t • v) = t ^ 2 * squaredLength v := by
    simp only [squaredLength, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have h2 : Real.sqrt (squaredLength (t • v)) = t * Real.sqrt (squaredLength v) := by
    rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  rw [h2]
  simp only [linearTerm, quadraticTerm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_163062.main := by
  intro ι _ _ p q a b q₁₁ q₁₂ q₂₂ Q hQ C
  constructor
  · intro H
    have hCmem : ∀ (i : ι) (u t : ℝ), u ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
        0 ≤ a - t * (Real.sqrt (squaredLength (edgePoint (p i) (q i) u)) - linearTerm b (edgePoint (p i) (q i) u))
          + t ^ 2 * Q (edgePoint (p i) (q i) u) := by
      intro i u t hu ht
      have := H (t • edgePoint (p i) (q i) u) ⟨i, u, t, hu, ht, rfl⟩
      rw [key163 a b _ q₁₁ q₁₂ q₂₂ t ht.1] at this
      exact this
    obtain ⟨i0⟩ := ‹Nonempty ι›
    refine ⟨?_, ?_⟩
    · have := hCmem i0 0 0 (by simp) (by simp)
      simpa using this
    · intro i u hu
      intro v s d
      have hv := hCmem i
      refine ⟨?_, ?_⟩
      · have := hv u 1 hu (by simp)
        have hd : d = s - linearTerm b v := rfl
        have : 0 ≤ a - 1 * d + 1 ^ 2 * Q v := this
        linarith
      · intro hd0 hd2
        have hQpos : 0 < Q v := by
          have := hQ v
          rcases this.lt_or_eq with h | h
          · exact h
          · exfalso; linarith
        have ht : d / (2 * Q v) ∈ Set.Icc (0:ℝ) 1 := by
          constructor
          · positivity
          · rw [div_le_one (by positivity)]; linarith
        have h := hv u (d / (2 * Q v)) hu ht
        have h' : 0 ≤ a - (d / (2 * Q v)) * d + (d / (2 * Q v)) ^ 2 * Q v := h
        have e : d = 2 * Q v * (d / (2 * Q v)) := by field_simp
        set t := d / (2 * Q v) with htdef
        rw [e] at h' ⊢
        nlinarith [mul_pos hQpos hQpos, sq_nonneg t]
  · rintro ⟨ha, H⟩ x ⟨i, u, t, hu, ht, rfl⟩
    rw [key163 a b _ q₁₁ q₁₂ q₂₂ t ht.1]
    obtain ⟨H1, H2⟩ := H i u hu
    have hQ0 := hQ (edgePoint (p i) (q i) u)
    change 0 ≤ a - t * (Real.sqrt (squaredLength (edgePoint (p i) (q i) u)) -
      linearTerm b (edgePoint (p i) (q i) u)) + t ^ 2 * Q (edgePoint (p i) (q i) u)
    generalize Real.sqrt (squaredLength (edgePoint (p i) (q i) u)) -
      linearTerm b (edgePoint (p i) (q i) u) = d at H1 H2 ⊢
    generalize Q (edgePoint (p i) (q i) u) = w at H1 H2 hQ0 ⊢
    obtain ⟨t0, t1⟩ := ht
    rcases le_or_gt d 0 with hd | hd
    · nlinarith [mul_nonneg t0 (neg_nonneg.mpr hd), sq_nonneg t, mul_nonneg (sq_nonneg t) hQ0]
    · rcases le_or_gt (2 * w) d with hd2 | hd2
      · have hA : 0 ≤ d - w - w * t := by nlinarith [mul_nonneg hQ0 (sub_nonneg.mpr t1)]
        nlinarith [mul_nonneg (sub_nonneg.mpr t1) hA]
      · have := H2 hd hd2
        have hwpos : 0 < w := by linarith
        nlinarith [sq_nonneg (2 * w * t - d)]
