import OMAStatements.S_mo_443835
import Mathlib

open Filter Topology

namespace Son18

lemma d2 {φ : ℝ → ℝ} {a : ℝ} (hloc : IsLocalMax φ a)
    (hnear : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ φ t) (hd2 : DifferentiableAt ℝ (deriv φ) a) :
    deriv φ a = 0 ∧ deriv (deriv φ) a ≤ 0 := by
  refine ⟨hloc.deriv_eq_zero, ?_⟩
  by_contra hneg
  push Not at hneg
  set c := deriv (deriv φ) a with hc
  set ψ : ℝ → ℝ := fun t => φ t - (c / 4) * (t - a) ^ 2 with hψ
  have hψd : deriv ψ =ᶠ[𝓝 a] fun t => deriv φ t - (c / 2) * (t - a) := by
    filter_upwards [hnear] with t ht
    have h1 : HasDerivAt (fun t => (c / 4) * (t - a) ^ 2) ((c / 4) * (2 * (t - a))) t := by
      have := ((hasDerivAt_id t).sub_const a).pow 2
      simpa using this.const_mul (c / 4)
    have := ht.hasDerivAt.sub h1
    have e : deriv (fun t => φ t - (c / 4) * (t - a) ^ 2) t = deriv φ t - (c / 4) * (2 * (t - a)) := this.deriv
    rw [hψ]
    rw [e]
    ring
  have hψd2 : deriv (deriv ψ) a = c / 2 := by
    rw [hψd.deriv_eq]
    have h1 : HasDerivAt (fun t => (c / 2) * (t - a)) (c / 2) a := by
      simpa using ((hasDerivAt_id a).sub_const a).const_mul (c / 2)
    have := hd2.hasDerivAt.sub h1
    have e : deriv (fun t => deriv φ t - (c / 2) * (t - a)) a = deriv (deriv φ) a - c / 2 := this.deriv
    rw [e]; ring
  have hψ0 : deriv ψ a = 0 := by
    rw [hψd.self_of_nhds]
    simp [hloc.deriv_eq_zero]
  have hcont : ContinuousAt ψ a := by
    have : DifferentiableAt ℝ φ a := hnear.self_of_nhds
    have h2 : ContinuousAt (fun t => (c / 4) * (t - a) ^ 2) a := by fun_prop
    exact this.continuousAt.sub h2
  have hmin : IsLocalMin ψ a := isLocalMin_of_deriv_deriv_pos (by rw [hψd2]; linarith) hψ0 hcont
  have h3 : ∀ᶠ t in 𝓝 a, φ t ≤ φ a ∧ ψ a ≤ ψ t := hloc.and hmin
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h3
  have := hball (y := a + r / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  obtain ⟨h4, h5⟩ := this
  simp only [hψ] at h5
  have : (a + r / 2 - a) ^ 2 > 0 := by
    have : a + r / 2 - a = r / 2 := by ring
    rw [this]; positivity
  nlinarith


lemma line (g : ℝ → ℝ) (a c ε δ : ℝ) (hW : 0 < c + a ^ 2)
    (hloc : IsLocalMax (fun t => g t + ε * (c + t ^ 2) + δ * Real.log (c + t ^ 2)) a)
    (hg : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ g t) (hg2 : DifferentiableAt ℝ (deriv g) a) :
    deriv g a + 2 * ε * a + 2 * δ * a / (c + a ^ 2) = 0 ∧
    deriv (deriv g) a + 2 * ε + 2 * δ * (c - a ^ 2) / (c + a ^ 2) ^ 2 ≤ 0 := by
  have hpos : ∀ᶠ t in 𝓝 a, 0 < c + t ^ 2 :=
    (continuous_const.add (continuous_pow 2)).continuousAt.eventually (lt_mem_nhds hW)
  have hh : ∀ t, 0 < c + t ^ 2 → HasDerivAt (fun t => ε * (c + t ^ 2) + δ * Real.log (c + t ^ 2))
      (2 * ε * t + δ * (2 * t / (c + t ^ 2))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => c + t ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add c)
    have h2 : HasDerivAt (fun t => ε * (c + t ^ 2) + δ * Real.log (c + t ^ 2))
        (ε * (2 * t) + δ * (2 * t / (c + t ^ 2))) t :=
      (h1.const_mul ε).add ((h1.log ht.ne').const_mul δ)
    refine h2.congr_deriv ?_
    ring
  have hk : ∀ t, 0 < c + t ^ 2 → HasDerivAt (fun t => 2 * ε * t + δ * (2 * t / (c + t ^ 2)))
      (2 * ε + 2 * δ * (c - t ^ 2) / (c + t ^ 2) ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => c + t ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add c)
    have h3 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 : HasDerivAt (fun t => 2 * ε * t + δ * (2 * t / (c + t ^ 2)))
        (2 * ε * 1 + δ * ((2 * (c + t ^ 2) - 2 * t * (2 * t)) / (c + t ^ 2) ^ 2)) t :=
      ((hasDerivAt_id t).const_mul (2 * ε)).add ((h3.div h1 ht.ne').const_mul δ)
    refine h2.congr_deriv ?_
    ring
  set φ : ℝ → ℝ := fun t => g t + ε * (c + t ^ 2) + δ * Real.log (c + t ^ 2) with hφ
  have hφd : ∀ᶠ t in 𝓝 a, HasDerivAt φ (deriv g t + (2 * ε * t + δ * (2 * t / (c + t ^ 2)))) t := by
    filter_upwards [hg, hpos] with t ht htp
    have h : HasDerivAt (fun t => g t + (ε * (c + t ^ 2) + δ * Real.log (c + t ^ 2)))
        (deriv g t + (2 * ε * t + δ * (2 * t / (c + t ^ 2)))) t := ht.hasDerivAt.add (hh t htp)
    have e : φ = fun t => g t + (ε * (c + t ^ 2) + δ * Real.log (c + t ^ 2)) := by
      funext t; simp [hφ, add_assoc]
    rw [e]; exact h
  have hderiv : deriv φ =ᶠ[𝓝 a] fun t => deriv g t + (2 * ε * t + δ * (2 * t / (c + t ^ 2))) := by
    filter_upwards [hφd] with t ht using ht.deriv
  have hk1 := hk a hW
  have hd2 : HasDerivAt (fun t => deriv g t + (2 * ε * t + δ * (2 * t / (c + t ^ 2))))
      (deriv (deriv g) a + (2 * ε + 2 * δ * (c - a ^ 2) / (c + a ^ 2) ^ 2)) a :=
    hg2.hasDerivAt.add hk1
  have hd2' : DifferentiableAt ℝ (deriv φ) a := (hd2.differentiableAt).congr_of_eventuallyEq hderiv
  obtain ⟨e1, e2⟩ := d2 hloc (hφd.mono fun t ht => ht.differentiableAt) hd2'
  rw [hderiv.deriv_eq, hd2.deriv] at e2
  have e1' := hderiv.self_of_nhds
  rw [e1'] at e1
  have e3 : 2 * δ * a / (c + a ^ 2) = δ * (2 * a / (c + a ^ 2)) := by ring
  constructor
  · linarith
  · linarith



open OMA.S_mo_443835

lemma weight_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    weight (Function.update x i t) = (weight x - x i ^ 2) + t ^ 2 := by
  unfold weight
  have : ∀ j, (Function.update x i t j) ^ 2 = Function.update (fun k => x k ^ 2) i (t ^ 2) j := by
    intro j; exact Function.apply_update (fun _ a => a ^ 2) x i t j
  simp_rw [this]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  have := Finset.add_sum_erase Finset.univ (fun k => x k ^ 2) (Finset.mem_univ i)
  linarith

lemma coordLine_update {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    coordLine u (Function.update x i t) i = coordLine u x i := by
  funext s
  simp [coordLine]

lemma flux_line {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    coordLine (flux u i) x i =
      fun t => ((weight x - x i ^ 2) + t ^ 2) * deriv (coordLine u x i) t := by
  funext t
  show flux u i (Function.update x i t) = _
  unfold flux
  rw [coordLine_update, Function.update_self, weight_update]

lemma nearby_diff {n : ℕ} (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) (hΩ : IsOpen Ω)
    (hd : ∀ x ∈ Ω, x ≠ 0 → ∀ i, DifferentiableAt ℝ (coordLine u x i) (x i) ∧
      DifferentiableAt ℝ (coordLine (flux u i) x i) (x i))
    (p : Fin n → ℝ) (hp : p ∈ Ω) (hp0 : p ≠ 0) (i : Fin n) :
    ∀ᶠ t in 𝓝 (p i), DifferentiableAt ℝ (coordLine u p i) t := by
  have hc : ContinuousAt (fun t : ℝ => Function.update p i t) (p i) :=
    (continuous_const.update i continuous_id).continuousAt
  have h0 : Function.update p i (p i) = p := Function.update_eq_self i p
  have a1 : ∀ᶠ y in 𝓝 (Function.update p i (p i)), y ∈ Ω := by
    rw [h0]; exact hΩ.mem_nhds hp
  have a2 : ∀ᶠ y in 𝓝 (Function.update p i (p i)), y ≠ 0 := by
    rw [h0]; exact isOpen_ne.mem_nhds hp0
  have h1 : ∀ᶠ t in 𝓝 (p i), Function.update p i t ∈ Ω := hc.eventually a1
  have h2 : ∀ᶠ t in 𝓝 (p i), Function.update p i t ≠ 0 := hc.eventually a2
  filter_upwards [h1, h2] with t ht ht0
  have := (hd _ ht ht0 i).1
  rw [coordLine_update] at this
  simpa using this

lemma line_u {n : ℕ} (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) (hΩ : IsOpen Ω)
    (hd : ∀ x ∈ Ω, x ≠ 0 → ∀ i, DifferentiableAt ℝ (coordLine u x i) (x i) ∧
      DifferentiableAt ℝ (coordLine (flux u i) x i) (x i))
    (p : Fin n → ℝ) (hp : p ∈ Ω) (hp0 : p ≠ 0) (i : Fin n) :
    DifferentiableAt ℝ (deriv (coordLine u p i)) (p i) ∧
    deriv (coordLine (flux u i) p i) (p i) =
      2 * p i * deriv (coordLine u p i) (p i) +
        weight p * deriv (deriv (coordLine u p i)) (p i) := by
  have hW : 0 < weight p := by
    unfold weight
    rcases Finset.sum_nonneg (fun j _ => sq_nonneg (p j)) |>.lt_or_eq with h | h
    · exact h
    · exfalso; apply hp0; funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p j))).mp h.symm j (Finset.mem_univ j)
      simpa using this
  set g := coordLine u p i with hg
  set c := weight p - p i ^ 2 with hc
  have hFd := (hd p hp hp0 i).2
  rw [flux_line] at hFd
  have hcpos : 0 < c + p i ^ 2 := by rw [hc]; linarith
  have hpos : ∀ᶠ t in 𝓝 (p i), 0 < c + t ^ 2 :=
    (continuous_const.add (continuous_pow 2)).continuousAt.eventually (lt_mem_nhds hcpos)
  have hgd : DifferentiableAt ℝ g (p i) := (hd p hp hp0 i).1
  have heq : deriv g =ᶠ[𝓝 (p i)] fun t => (((c + t ^ 2) * deriv g t)) / (c + t ^ 2) := by
    filter_upwards [hpos] with t ht
    field_simp
  have hdd : DifferentiableAt ℝ (deriv g) (p i) := by
    have : DifferentiableAt ℝ (fun t => ((c + t ^ 2) * deriv g t) / (c + t ^ 2)) (p i) :=
      hFd.div (by fun_prop) hcpos.ne'
    exact this.congr_of_eventuallyEq heq
  refine ⟨hdd, ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => c + t ^ 2) (2 * p i) (p i) := by
    simpa using ((hasDerivAt_pow 2 (p i)).const_add c)
  have h2 := h1.mul hdd.hasDerivAt
  have h3 : deriv (fun t => (c + t ^ 2) * deriv g t) (p i) = _ := h2.deriv
  rw [flux_line]
  rw [h3]
  have : weight p = c + p i ^ 2 := by rw [hc]; ring
  rw [this]

lemma coordLine_v {n : ℕ} (u : (Fin n → ℝ) → ℝ) (ε δ : ℝ) (p : Fin n → ℝ) (i : Fin n) :
    coordLine (fun y => u y + ε * weight y + δ * Real.log (weight y)) p i =
      fun t => coordLine u p i t + ε * ((weight p - p i ^ 2) + t ^ 2) +
        δ * Real.log ((weight p - p i ^ 2) + t ^ 2) := by
  funext t
  simp only [coordLine]
  rw [weight_update]


lemma term_ineq (D D2 p c ε δ : ℝ) (hW : 0 < c + p ^ 2)
    (e1 : D + 2 * ε * p + 2 * δ * p / (c + p ^ 2) = 0)
    (e2 : D2 + 2 * ε + 2 * δ * (c - p ^ 2) / (c + p ^ 2) ^ 2 ≤ 0) :
    2 * p * D + (c + p ^ 2) * D2 ≤ -4 * ε * p ^ 2 - 2 * ε * (c + p ^ 2) - 2 * δ := by
  set W := c + p ^ 2 with hWdef
  have hD : D = -2 * ε * p - 2 * δ * p / W := by linarith
  have h2 : D2 ≤ -2 * ε - 2 * δ * (c - p ^ 2) / W ^ 2 := by linarith
  have h3 : W * D2 ≤ W * (-2 * ε - 2 * δ * (c - p ^ 2) / W ^ 2) :=
    mul_le_mul_of_nonneg_left h2 hW.le
  have h4 : W * (-2 * ε - 2 * δ * (c - p ^ 2) / W ^ 2) = -2 * ε * W - 2 * δ * (c - p ^ 2) / W := by
    field_simp
  have h5 : 2 * p * D = -4 * ε * p ^ 2 - 4 * δ * p ^ 2 / W := by
    rw [hD]; field_simp; ring
  have h6 : 4 * δ * p ^ 2 / W + 2 * δ * (c - p ^ 2) / W = 2 * δ := by
    field_simp; rw [hWdef]; ring
  linarith

lemma interior_false {n : ℕ} (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) (hΩ : IsOpen Ω)
    (hd : ∀ x ∈ Ω, x ≠ 0 → ∀ i, DifferentiableAt ℝ (coordLine u x i) (x i) ∧
      DifferentiableAt ℝ (coordLine (flux u i) x i) (x i))
    (hineq : ∀ x ∈ Ω, x ≠ 0 →
      -(∑ i, deriv (coordLine (flux u i) x i) (x i)) / weight x ≤ 0)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) [NeZero n]
    (p : Fin n → ℝ) (hp : p ∈ Ω) (hp0 : p ≠ 0)
    (hmax : IsLocalMax (fun y => u y + ε * weight y + δ * Real.log (weight y)) p) : False := by
  have hW : 0 < weight p := by
    unfold weight
    rcases Finset.sum_nonneg (fun j _ => sq_nonneg (p j)) |>.lt_or_eq with h | h
    · exact h
    · exfalso; apply hp0; funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p j))).mp h.symm j (Finset.mem_univ j)
      simpa using this
  have hS : 0 ≤ ∑ i, deriv (coordLine (flux u i) p i) (p i) := by
    have h := hineq p hp hp0
    rw [neg_div, neg_nonpos] at h
    by_contra hneg
    push Not at hneg
    exact absurd h (not_le.mpr (div_neg_of_neg_of_pos hneg hW))
  have key : ∀ i, deriv (coordLine (flux u i) p i) (p i) ≤
      -4 * ε * p i ^ 2 - 2 * ε * weight p - 2 * δ := by
    intro i
    have hcw : (weight p - p i ^ 2) + p i ^ 2 = weight p := by ring
    have hpos : 0 < (weight p - p i ^ 2) + p i ^ 2 := by rw [hcw]; exact hW
    have hc : ContinuousAt (fun t : ℝ => Function.update p i t) (p i) :=
      (continuous_const.update i continuous_id).continuousAt
    have hloc : IsLocalMax (coordLine (fun y => u y + ε * weight y + δ * Real.log (weight y)) p i) (p i) := by
      have h1 : ∀ᶠ t in 𝓝 (p i), (fun y => u y + ε * weight y + δ * Real.log (weight y)) (Function.update p i t)
          ≤ (fun y => u y + ε * weight y + δ * Real.log (weight y)) p := by
        have h0 : Function.update p i (p i) = p := Function.update_eq_self i p
        have a1 : ∀ᶠ y in 𝓝 (Function.update p i (p i)),
            (fun y => u y + ε * weight y + δ * Real.log (weight y)) y ≤
              (fun y => u y + ε * weight y + δ * Real.log (weight y)) p := by
          rw [h0]; exact hmax
        exact hc.eventually a1
      unfold IsLocalMax IsMaxFilter
      filter_upwards [h1] with t ht
      simpa [coordLine] using ht
    rw [coordLine_v] at hloc
    obtain ⟨hdd, hflux⟩ := line_u Ω u hΩ hd p hp hp0 i
    obtain ⟨e1, e2⟩ := line (coordLine u p i) (p i) (weight p - p i ^ 2) ε δ hpos hloc
      (nearby_diff Ω u hΩ hd p hp hp0 i) hdd
    rw [hflux]
    have := term_ineq _ _ _ _ ε δ hpos e1 e2
    rw [hcw] at this
    exact this
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hw : ∑ i, p i ^ 2 = weight p := rfl
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have : ∑ i, -4 * ε * p i ^ 2 = -4 * ε * weight p := by
    rw [← hw, Finset.mul_sum]
  nlinarith [mul_pos hε hW, mul_pos hδ hn, mul_pos (mul_pos hε hW) hn]

lemma weight_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < weight x := by
  unfold weight
  rcases Finset.sum_nonneg (fun j _ => sq_nonneg (x j)) |>.lt_or_eq with h | h
  · exact h
  · exfalso; apply hx; funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h.symm j (Finset.mem_univ j)
    simpa using this

end Son18

open OMA.S_mo_443835 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_443835.main := by
  intro n _ Ω u hΩ hbd hcont hdiff hineq hfr x0 hx0
  have hwc : Continuous (weight : (Fin n → ℝ) → ℝ) := by unfold weight; fun_prop
  have key : ∀ x0 ∈ Ω, x0 ≠ 0 → u x0 ≤ 0 := by
    intro x0 hx0 hx00
    by_contra hpos
    push Not at hpos
    set u0 := u x0 with hu0
    have hKc : IsCompact (closure Ω) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hbd.closure
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
    obtain ⟨B', hB'⟩ := hKc.exists_bound_of_continuousOn hwc.continuousOn
    set B := max B' 1 with hBdef
    have hB1 : 1 ≤ B := le_max_right _ _
    have hBpos : 0 < B := by linarith
    have hwB : ∀ x ∈ closure Ω, weight x ≤ B := by
      intro x hx
      have := hB' x hx
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    have hW0 : 0 < weight x0 := Son18.weight_pos hx00
    set ℓ0 := Real.log (weight x0) with hℓ0
    set LB := Real.log B with hLBdef
    have hLB : 0 ≤ LB := Real.log_nonneg hB1
    set D := |ℓ0| + LB + 1 with hD
    have hDpos : 0 < D := by have := abs_nonneg ℓ0; linarith
    set ε := u0 / (8 * B) with hεdef
    set δ := u0 / (8 * D) with hδdef
    have hε : 0 < ε := by positivity
    have hδ : 0 < δ := by positivity
    have hεB : ε * B = u0 / 8 := by rw [hεdef]; field_simp
    have hδD : δ * D = u0 / 8 := by rw [hδdef]; field_simp
    set ρ2 := min (weight x0) (Real.exp (-(M + 1) / δ)) with hρ2
    have hρ : 0 < ρ2 := lt_min hW0 (Real.exp_pos _)
    set K := closure Ω ∩ {x | ρ2 ≤ weight x} with hKdef
    have hK : IsCompact K := hKc.inter_right (isClosed_le continuous_const hwc)
    set v : (Fin n → ℝ) → ℝ := fun y => u y + ε * weight y + δ * Real.log (weight y) with hv
    have hvc : ContinuousOn v K := by
      have h1 : ContinuousOn u K := hcont.mono Set.inter_subset_left
      have h2 : ContinuousOn (fun y => Real.log (weight y)) K := by
        refine ContinuousOn.log hwc.continuousOn (fun y hy => ?_)
        exact (lt_of_lt_of_le hρ hy.2).ne'
      exact (h1.add (continuousOn_const.mul hwc.continuousOn)).add (continuousOn_const.mul h2)
    have hx0K : x0 ∈ K := ⟨subset_closure hx0, (show ρ2 ≤ weight x0 from min_le_left _ _)⟩
    obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn ⟨x0, hx0K⟩ hvc
    have hvx0 : 7 * u0 / 8 ≤ v x0 := by
      show 7 * u0 / 8 ≤ u x0 + ε * weight x0 + δ * Real.log (weight x0)
      have h1 : 0 ≤ ε * weight x0 := by positivity
      have h2 : -(δ * |ℓ0|) ≤ δ * ℓ0 := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le ℓ0) hδ.le
        linarith
      have h3 : δ * |ℓ0| ≤ u0 / 8 := by
        calc δ * |ℓ0| ≤ δ * D := mul_le_mul_of_nonneg_left (by linarith) hδ.le
          _ = u0 / 8 := hδD
      linarith
    have hvp : v x0 ≤ v p := hpmax hx0K
    have hpcl : p ∈ closure Ω := hpK.1
    have hρp : ρ2 ≤ weight p := hpK.2
    have hWp : 0 < weight p := lt_of_lt_of_le hρ hρp
    have hεW : ε * weight p ≤ u0 / 8 := by
      calc ε * weight p ≤ ε * B := mul_le_mul_of_nonneg_left (hwB p hpcl) hε.le
        _ = u0 / 8 := hεB
    by_cases hpΩ : p ∈ Ω
    · rcases hρp.lt_or_eq with hlt | heq
      · have hnhds : K ∈ 𝓝 p := by
          have : Ω ∩ {x | ρ2 < weight x} ⊆ K := fun x hx => ⟨subset_closure hx.1, (show ρ2 ≤ weight x from hx.2.le)⟩
          exact Filter.mem_of_superset
            ((hΩ.inter (isOpen_lt continuous_const hwc)).mem_nhds ⟨hpΩ, hlt⟩) this
        have hloc : IsLocalMax v p := hpmax.isLocalMax hnhds
        have hp0 : p ≠ 0 := fun h => by simp [h, weight] at hWp
        exact Son18.interior_false Ω u hΩ hdiff hineq ε δ hε hδ p hpΩ hp0 hloc
      · have hup : u p ≤ M := by
          have := hM p hpcl
          rw [Real.norm_eq_abs] at this
          exact (le_abs_self _).trans this
        have hlog : Real.log (weight p) ≤ -(M + 1) / δ := by
          rw [Real.log_le_iff_le_exp hWp, ← heq]
          exact min_le_right _ _
        have h5 : δ * Real.log (weight p) ≤ -(M + 1) := by
          calc δ * Real.log (weight p) ≤ δ * (-(M + 1) / δ) :=
                mul_le_mul_of_nonneg_left hlog hδ.le
            _ = -(M + 1) := by field_simp
        have h6 : v p ≤ M + u0 / 8 - (M + 1) := by
          show u p + ε * weight p + δ * Real.log (weight p) ≤ _
          linarith
        linarith
    · have hfp : p ∈ frontier Ω := by
        rw [frontier, hΩ.interior_eq]; exact ⟨hpcl, hpΩ⟩
      have hup : u p = 0 := hfr p hfp
      have hlog : Real.log (weight p) ≤ LB := Real.log_le_log hWp (hwB p hpcl)
      have h5 : δ * Real.log (weight p) ≤ u0 / 8 := by
        calc δ * Real.log (weight p) ≤ δ * LB := mul_le_mul_of_nonneg_left hlog hδ.le
          _ ≤ δ * D := mul_le_mul_of_nonneg_left (by have := abs_nonneg ℓ0; linarith) hδ.le
          _ = u0 / 8 := hδD
      have h6 : v p ≤ u0 / 8 + u0 / 8 := by
        show u p + ε * weight p + δ * Real.log (weight p) ≤ _
        linarith
      linarith
  by_cases h0 : x0 = 0
  · by_contra hpos
    push Not at hpos
    subst h0
    have hcA : ContinuousAt u 0 :=
      hcont.continuousAt (Filter.mem_of_superset (hΩ.mem_nhds hx0) subset_closure)
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin n → ℝ), 0 < u y := hcA.eventually (lt_mem_nhds hpos)
    have h2 : ∀ᶠ y in 𝓝 (0 : Fin n → ℝ), y ∈ Ω := hΩ.mem_nhds hx0
    haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
    have h3 : ∀ᶠ y in 𝓝[{0}ᶜ] (0 : Fin n → ℝ), 0 < u y ∧ y ∈ Ω :=
      (h1.and h2).filter_mono nhdsWithin_le_nhds
    have h4 : ∀ᶠ y in 𝓝[{0}ᶜ] (0 : Fin n → ℝ), y ∈ ({0}ᶜ : Set (Fin n → ℝ)) :=
      self_mem_nhdsWithin
    haveI : (𝓝[{0}ᶜ] (0 : Fin n → ℝ)).NeBot := inferInstance
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := (h3.and h4).exists
    have := key y hy2 hy3
    linarith
  · exact key x0 hx0 h0
