import OMAStatements.S_arxiv_2503_11847

-- Problem: A Spiral Bicycle Track that Can Be Traced by a Unicycle
-- Upstream: formal-conjectures statements/arxiv-2503.11847.lean:0 (declaration OMA.S_arxiv_2503_11847.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2503_11847 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11847.main := by
  intro t ht
  have hpi := Real.pi_pos
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hq : 0 < t / (2 * Real.pi) := by positivity
  set r := Real.sqrt (t / (2 * Real.pi)) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hr2 : r ^ 2 = t / (2 * Real.pi) := Real.sq_sqrt hq.le
  set u : ℝ := (1 / (2 * Real.pi)) / (2 * r) with hu
  have hrd : HasDerivAt (fun x : ℝ => Real.sqrt (x / (2 * Real.pi))) u t := by
    have h := ((hasDerivAt_id t).div_const (2 * Real.pi)).sqrt hq.ne'
    simpa [hu, hrdef] using h
  have hdx : deriv rearX t = u * Real.cos t - r * Real.sin t := by
    have h := hrd.mul (Real.hasDerivAt_cos t)
    have : deriv rearX t = _ := h.deriv
    rw [this]; try ring
  have hdy : deriv rearY t = u * Real.sin t + r * Real.cos t := by
    have h := hrd.mul (Real.hasDerivAt_sin t)
    have : deriv rearY t = _ := h.deriv
    rw [this]; try ring
  have hu0 : 0 < u := by rw [hu]; positivity
  have hsc := Real.sin_sq_add_cos_sq t
  have hspeed2 : (u * Real.cos t - r * Real.sin t) ^ 2 + (u * Real.sin t + r * Real.cos t) ^ 2 = u ^ 2 + r ^ 2 := by
    nlinarith [hsc]
  have hspos : 0 < Real.sqrt (u ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hss : Real.sqrt (u ^ 2 + r ^ 2) ^ 2 = u ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hru : r * u = 1 / (4 * Real.pi) := by
    rw [hu]; field_simp; ring
  have hkey : (1 / (2 * Real.pi)) / Real.sqrt (u ^ 2 + r ^ 2) =
      Real.sqrt (2 * t / Real.pi) / Real.sqrt (1 + 4 * t ^ 2) := by
    have h1 : 0 < Real.sqrt (1 + 4 * t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < Real.sqrt (2 * t / Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hA : 0 ≤ (1 / (2 * Real.pi)) / Real.sqrt (u ^ 2 + r ^ 2) := by positivity
    have hB : 0 ≤ Real.sqrt (2 * t / Real.pi) / Real.sqrt (1 + 4 * t ^ 2) := by positivity
    rw [← sq_eq_sq₀ hA hB]
    simp only [div_pow]
    rw [hss, Real.sq_sqrt (show (0:ℝ) ≤ 2 * t / Real.pi by positivity), Real.sq_sqrt (show (0:ℝ) ≤ 1 + 4 * t ^ 2 by positivity)]
    have hu2 : u ^ 2 = 1 / (16 * Real.pi ^ 2 * r ^ 2) := by
      rw [hu]; field_simp; ring
    rw [hu2, hr2]
    field_simp
    ring
  unfold frontRadius
  simp only []
  rw [hdx, hdy, hspeed2]
  congr 1
  have hrx : rearX t = r * Real.cos t := rfl
  have hry : rearY t = r * Real.sin t := rfl
  rw [hrx, hry]
  have hs0 : Real.sqrt (u ^ 2 + r ^ 2) ≠ 0 := hspos.ne'
  have e1 : (r * Real.cos t + (u * Real.cos t - r * Real.sin t) / Real.sqrt (u ^ 2 + r ^ 2)) ^ 2 +
      (r * Real.sin t + (u * Real.sin t + r * Real.cos t) / Real.sqrt (u ^ 2 + r ^ 2)) ^ 2 =
      r ^ 2 + 2 * (r * u) / Real.sqrt (u ^ 2 + r ^ 2) + (u ^ 2 + r ^ 2) / Real.sqrt (u ^ 2 + r ^ 2) ^ 2 := by
    field_simp
    nlinarith [hsc]
  rw [e1, hss, div_self (by positivity), hru]
  have : 2 * (1 / (4 * Real.pi)) / Real.sqrt (u ^ 2 + r ^ 2) = (1 / (2 * Real.pi)) / Real.sqrt (u ^ 2 + r ^ 2) := by
    congr 1; field_simp; ring
  rw [this, hkey, hr2]
  ring


