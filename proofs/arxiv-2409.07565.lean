import OMAStatements.S_arxiv_2409_07565

-- Problem: Bootstrapping the critical behavior of multi-matrix models
-- Upstream: formal-conjectures statements/arxiv-2409.07565.lean:0 (declaration OMA.S_arxiv_2409_07565.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter
open scoped Topology
open OMA.S_arxiv_2409_07565

namespace Son71

lemma part1 {R : Type} [Ring R] [Algebra ℝ R] (tr : R →ₗ[ℝ] ℝ)
    (hc : ∀ U V, tr (U * V) = tr (V * U)) (g : ℝ) (A B : R) :
    doubleAction tr g A B =
        singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A + B)) +
        singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A - B)) := by
  unfold doubleAction singleAction
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : ((Real.sqrt 2)⁻¹) ^ 4 = 1 / 4 := by
    have : ((Real.sqrt 2)⁻¹) ^ 4 = (((Real.sqrt 2)⁻¹) ^ 2) ^ 2 := by ring
    rw [this, h2]; norm_num
  rw [smul_pow, smul_pow, smul_pow, smul_pow, h2, h4]
  have e2 : (A + B) ^ 2 + (A - B) ^ 2 = (2 : ℝ) • (A ^ 2 + B ^ 2) := by
    rw [two_smul]; noncomm_ring
  have e4 : (A + B) ^ 4 + (A - B) ^ 4 = (2 : ℝ) • (A ^ 4 + B ^ 4 + A * A * B * B + A * B * B * A
      + B * B * A * A + B * A * A * B + A * B * A * B + B * A * B * A) := by
    rw [two_smul]; noncomm_ring
  have t2 : tr ((1 / 2 : ℝ) • (A + B) ^ 2) + tr ((1 / 2 : ℝ) • (A - B) ^ 2) = tr (A ^ 2 + B ^ 2) := by
    rw [← map_add, ← smul_add, e2, smul_smul]; norm_num
  have t4 : tr ((1 / 4 : ℝ) • (A + B) ^ 4) + tr ((1 / 4 : ℝ) • (A - B) ^ 4)
      = (1 / 2 : ℝ) * (tr (A ^ 4 + B ^ 4) + 4 * tr (A ^ 2 * B ^ 2) + 2 * tr (A * B * A * B)) := by
    rw [← map_add, ← smul_add, e4, smul_smul]
    have c1 : tr (A * B * B * A) = tr (A * A * B * B) := by
      simpa [mul_assoc] using hc (A * B * B) A
    have c2 : tr (B * B * A * A) = tr (A * A * B * B) := by
      simpa [mul_assoc] using hc (B * B) (A * A)
    have c3 : tr (B * A * A * B) = tr (A * A * B * B) := by
      simpa [mul_assoc] using hc B (A * A * B)
    have c4 : tr (B * A * B * A) = tr (A * B * A * B) := by
      simpa [mul_assoc] using hc (B * A * B) A
    have c5 : A * A * B * B = A ^ 2 * B ^ 2 := by noncomm_ring
    simp only [map_add, map_smul, c1, c2, c3, c4, c5, smul_eq_mul]
    ring
  have t2' := t2
  simp only [map_smul, smul_eq_mul] at t2' t4
  simp only [map_smul, smul_eq_mul, map_add]
  simp only [map_add] at t2' t4 ⊢
  linear_combination (-1/2 : ℝ) * t2' + (-g/2) * t4


lemma part2 (g : ℝ) (hg : critical < g) (hg0 : g ≠ 0) :
    freeEnergyDerivative g = (secondMoment g - 1) / (2 * g) := by
  unfold freeEnergyDerivative secondMoment critical at *
  have hpos : 0 < 1 + 24 * g := by linarith
  set s := Real.sqrt (1 + 24 * g) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hs2 : s ^ 2 = 1 + 24 * g := Real.sq_sqrt hpos.le
  have hg' : g = (s ^ 2 - 1) / 24 := by linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h; apply hg0; rw [hg']; have : s = 1 := by linarith
    rw [this]; norm_num
  have h1 : 1 + s ≠ 0 := by linarith
  simp only []
  have : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
  have h3 : s + 1 ≠ 0 := by linarith
  rw [hg', this]
  field_simp
  ring

lemma fe_eq (h : ℝ) (hh : 0 < h) :
    freeEnergyDerivative (critical + h) =
      -4 * (1 + 3 * (Real.sqrt 24 * Real.sqrt h)) / (1 + Real.sqrt 24 * Real.sqrt h) ^ 3 := by
  unfold freeEnergyDerivative critical
  have : 1 + 24 * (-1 / 24 + h) = 24 * h := by ring
  simp only [this]
  rw [Real.sqrt_mul (by norm_num)]

lemma tend_sqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.sqrt_pos.2 hx

lemma tend_sqrt' : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_nhdsWithin_iff.1 tend_sqrt).1.mono_right (by simp)

lemma part4 : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 0) := by
  have hr2 : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 24 := Real.sqrt_pos.2 (by norm_num)
  generalize hr : Real.sqrt 24 = r at hr2 hr0
  have hc : ContinuousAt (fun t : ℝ => 4 * 24 * t * (3 + r * t) / (1 + r * t) ^ 3) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp
  have ht : Tendsto (fun t : ℝ => 4 * 24 * t * (3 + r * t) / (1 + r * t) ^ 3) (𝓝 0) (𝓝 0) := by
    have := hc.tendsto; simpa using this
  have := ht.comp tend_sqrt'
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh : 0 < h := hh
  have ht0 : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  simp only [Function.comp, fe_eq h hh, hr]
  have h1 : 1 + r * Real.sqrt h ≠ 0 := by positivity
  generalize Real.sqrt h = t at *
  subst hsq
  field_simp
  have r3 : r ^ 3 = 24 * r := by rw [pow_succ, hr2]
  have r4 : r ^ 4 = 576 := by nlinarith
  ring_nf
  simp only [hr2, r3, r4]
  ring

lemma part5 : Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4 - 288 * h) /
        (h * Real.sqrt h))
      (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by
  have hr2 : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 24 := Real.sqrt_pos.2 (by norm_num)
  generalize hr : Real.sqrt 24 = r at hr2 hr0
  have hfe := fe_eq
  simp only [hr] at hfe
  have hc : ContinuousAt (fun t : ℝ => -4 * 24 * r * (8 + 9 * (r * t) + 3 * (r * t) ^ 2)
      / (1 + r * t) ^ 3) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp
  have ht : Tendsto (fun t : ℝ => -4 * 24 * r * (8 + 9 * (r * t) + 3 * (r * t) ^ 2)
      / (1 + r * t) ^ 3) (𝓝 0) (𝓝 (-768 * r)) := by
    have := hc.tendsto; convert this using 2; simp; ring
  have := ht.comp tend_sqrt'
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh : 0 < h := hh
  have ht0 : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  simp only [Function.comp, hfe h hh]
  have h1 : 1 + r * Real.sqrt h ≠ 0 := by positivity
  generalize Real.sqrt h = t at *
  subst hsq
  field_simp
  have r3 : r ^ 3 = 24 * r := by rw [pow_succ, hr2]
  have r4 : r ^ 4 = 576 := by nlinarith
  ring_nf
  simp only [hr2, r3, r4]
  ring

lemma part3 (hp4 : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 0)) (c d : ℝ) (hT : Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) - c) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 d)) : c = -4 ∧ d = 0 := by
  have hr0 : 0 < Real.sqrt 24 := Real.sqrt_pos.2 (by norm_num)
  have hF : Tendsto (fun h : ℝ => freeEnergyDerivative (critical + h)) (𝓝[>] 0) (𝓝 (-4)) := by
    have hc : ContinuousAt (fun t : ℝ => -4 * (1 + 3 * (Real.sqrt 24 * t)) / (1 + Real.sqrt 24 * t) ^ 3) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simp
    have ht : Tendsto (fun t : ℝ => -4 * (1 + 3 * (Real.sqrt 24 * t)) / (1 + Real.sqrt 24 * t) ^ 3)
        (𝓝 0) (𝓝 (-4)) := by
      have := hc.tendsto; simpa using this
    refine (ht.comp tend_sqrt').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (fe_eq h hh).symm
  have hprod : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) - c)) (𝓝[>] 0) (𝓝 (d * 0)) := by
    have := hT.mul tend_sqrt'
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have : Real.sqrt h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
    field_simp
  have hlim : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) - c)) (𝓝[>] 0) (𝓝 (-4 - c)) :=
    hF.sub_const c
  have hc : c = -4 := by
    have := tendsto_nhds_unique hlim hprod
    linarith
  subst hc
  refine ⟨rfl, ?_⟩
  have h2 : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) - -4) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 0) := by simpa [sub_neg_eq_add] using hp4
  exact tendsto_nhds_unique hT h2

end Son71

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_07565.main := by
  refine ⟨fun {R} _ _ tr hc g A B => Son71.part1 tr hc g A B, Son71.part2, ?_, Son71.part4, Son71.part5⟩
  exact fun c d hT => Son71.part3 Son71.part4 c d hT
