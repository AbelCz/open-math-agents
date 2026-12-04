import OMAStatements.S_arxiv_2404_07013

-- Problem: Numerical approximation of SDEs driven by fractional Brownian motion for all $H\in(0,1)$ using WIS integration
-- Upstream: formal-conjectures statements/arxiv-2404.07013.lean:0 (declaration OMA.S_arxiv_2404_07013.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma OMA.fab_A (p s t : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hst : s ≤ t) :
    t ^ p - s ^ p ≤ (t - s) ^ p ∧ 0 ≤ t ^ p - s ^ p := by
  constructor
  · have h := Real.rpow_add_le_add_rpow hs (sub_nonneg.mpr hst) hp0.le hp1
    rw [add_sub_cancel] at h
    linarith
  · exact sub_nonneg.mpr (Real.rpow_le_rpow hs hst hp0.le)

lemma OMA.fab_B (p s t T : ℝ) (hp : 1 < p) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    t ^ p - s ^ p ≤ p * T ^ (p - 1) * (t - s) ∧ 0 ≤ t ^ p - s ^ p := by
  have hp0 : 0 < p := by linarith
  refine ⟨?_, sub_nonneg.mpr (Real.rpow_le_rpow hs hst hp0.le)⟩
  rcases (le_trans hs hst).eq_or_lt with ht | ht
  · have hs0 : s = 0 := by linarith
    rw [← ht, hs0]
    simp
  · have ha : 0 < t ^ p := Real.rpow_pos_of_pos ht p
    have hb := one_add_mul_self_le_rpow_one_add (s := (s - t) / t)
      (by rw [le_div_iff₀ ht]; linarith) hp.le
    have e1 : 1 + (s - t) / t = s / t := by field_simp; ring
    rw [e1, Real.div_rpow hs ht.le, le_div_iff₀ ha] at hb
    have e2 : (1 + p * ((s - t) / t)) * t ^ p = t ^ p - p * (t ^ p / t) * (t - s) := by
      field_simp
      ring
    have e3 : t ^ (p - 1) = t ^ p / t := Real.rpow_sub_one ht.ne' p
    have h4 : t ^ (p - 1) ≤ T ^ (p - 1) := Real.rpow_le_rpow ht.le htT (by linarith)
    have h5 : p * t ^ (p - 1) * (t - s) ≤ p * T ^ (p - 1) * (t - s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hp0.le) (sub_nonneg.mpr hst)
    rw [e3] at h5
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07013.main := by
  intro H T t s hH ht hs
  obtain ⟨ht0, htT⟩ := ht
  obtain ⟨hs0, hsT⟩ := hs
  constructor
  · intro hH2
    rcases le_total s t with h | h
    · obtain ⟨h1, h2⟩ := OMA.fab_A (2 * H) s t (by linarith) (by linarith) hs0 h
      rw [abs_of_nonneg h2, abs_of_nonneg (sub_nonneg.mpr h)]
      exact h1
    · obtain ⟨h1, h2⟩ := OMA.fab_A (2 * H) t s (by linarith) (by linarith) ht0 h
      rw [abs_sub_comm, abs_of_nonneg h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact h1
  · intro hH2
    rcases le_total s t with h | h
    · obtain ⟨h1, h2⟩ := OMA.fab_B (2 * H) s t T (by linarith) hs0 h htT
      rw [abs_of_nonneg h2, abs_of_nonneg (sub_nonneg.mpr h)]
      exact h1
    · obtain ⟨h1, h2⟩ := OMA.fab_B (2 * H) t s T (by linarith) ht0 h hsT
      rw [abs_sub_comm, abs_of_nonneg h2, abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr h)]
      exact h1
