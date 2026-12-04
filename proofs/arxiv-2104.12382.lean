import OMAStatements.S_arxiv_2104_12382

namespace Fab4AR
open OMA.S_arxiv_2104_12382 Set

noncomputable def γ : ℝ → Point := fun t => ![Real.cos t, Real.sin t, 0]
noncomputable def R (a b : ℝ) : ℝ → Point := fun t => ![a * Real.cos t, a * Real.sin t, b]

theorem hγ (t : ℝ) : HasDerivAt γ ![-Real.sin t, Real.cos t, 0] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun x => Real.cos x) (-Real.sin t) t
    exact Real.hasDerivAt_cos t
  · show HasDerivAt (fun x => Real.sin x) (Real.cos t) t
    exact Real.hasDerivAt_sin t
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t
    exact hasDerivAt_const t 0

theorem hR (a b t : ℝ) : HasDerivAt (R a b) ![a * -Real.sin t, a * Real.cos t, 0] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun x => a * Real.cos x) (a * -Real.sin t) t
    exact (Real.hasDerivAt_cos t).const_mul a
  · show HasDerivAt (fun x => a * Real.sin x) (a * Real.cos t) t
    exact (Real.hasDerivAt_sin t).const_mul a
  · show HasDerivAt (fun _ : ℝ => b) 0 t
    exact hasDerivAt_const t b

theorem dγ (t : ℝ) : deriv γ t = ![-Real.sin t, Real.cos t, 0] := (hγ t).deriv
theorem dR (a b t : ℝ) : deriv (R a b) t = ![a * -Real.sin t, a * Real.cos t, 0] := (hR a b t).deriv

theorem dot_vec (n : Point) (x y z : ℝ) : dot n ![x, y, z] = n 0 * x + n 1 * y + n 2 * z := by
  simp [dot, Fin.sum_univ_three]

theorem vec_dot (x y z x' y' z' : ℝ) : dot ![x, y, z] ![x', y', z'] = x * x' + y * y' + z * z' := by
  simp [dot, Fin.sum_univ_three]

theorem par_apply (a b t s : ℝ) : parametrization γ (R a b) (t, s) =
    ![(1 + s * a) * Real.cos t, (1 + s * a) * Real.sin t, s * b] := by
  ext i
  fin_cases i
  · show Real.cos t + s * (a * Real.cos t) = (1 + s * a) * Real.cos t
    ring
  · show Real.sin t + s * (a * Real.sin t) = (1 + s * a) * Real.sin t
    ring
  · show (0 : ℝ) + s * b = s * b
    ring

theorem rho_pos (a b s : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0) (h1 : -1 ≤ s) (h2 : s ≤ 1) :
    0 < 1 + s * a := by
  have hb2 : 0 < b ^ 2 := by positivity
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (s + a)]

theorem dotTr (a b t : ℝ) : dot (deriv γ t) (R a b t) = 0 := by
  rw [dγ]
  show dot ![-Real.sin t, Real.cos t, 0] ![a * Real.cos t, a * Real.sin t, b] = 0
  rw [vec_dot]
  ring

theorem dotrr (a b t : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : dot (R a b t) (R a b t) = 1 := by
  show dot ![a * Real.cos t, a * Real.sin t, b] ![a * Real.cos t, a * Real.sin t, b] = 1
  rw [vec_dot]
  have := Real.sin_sq_add_cos_sq t
  nlinarith

theorem span_eq (a b t : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : spanSq (deriv γ t) (R a b t) = 1 := by
  unfold spanSq
  rw [dotTr, dotrr a b t hab]
  simp

theorem rib (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0) : IsRibbon 1 1 γ (R a b) where
  smooth := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · show ContDiff ℝ ⊤ (fun x => a * Real.cos x)
      exact contDiff_const.mul Real.contDiff_cos
    · show ContDiff ℝ ⊤ (fun x => a * Real.sin x)
      exact contDiff_const.mul Real.contDiff_sin
    · show ContDiff ℝ ⊤ (fun _ : ℝ => b)
      exact contDiff_const
  embedded := by
    rintro ⟨t, s⟩ hx ⟨t', s'⟩ hy h
    simp only [strip, Set.mem_prod, Set.mem_Icc] at hx hy
    obtain ⟨⟨ht0, ht1⟩, hs0, hs1⟩ := hx
    obtain ⟨⟨ht0', ht1'⟩, hs0', hs1'⟩ := hy
    rw [par_apply, par_apply] at h
    have h0 : (1 + s * a) * Real.cos t = (1 + s' * a) * Real.cos t' := congrFun h 0
    have h2 : s * b = s' * b := congrFun h 2
    have hs : s = s' := mul_right_cancel₀ hb h2
    subst hs
    have hρ := rho_pos a b s hab hb hs0 hs1
    have hc : Real.cos t = Real.cos t' := mul_left_cancel₀ hρ.ne' h0
    have hpi := Real.pi_gt_three
    have ht : t = t' := Real.injOn_cos ⟨ht0, by linarith⟩ ⟨ht0', by linarith⟩ hc
    rw [ht]
  compact := by
    have hc : Continuous (parametrization γ (R a b)) := by
      have e : parametrization γ (R a b) = fun x : ℝ × ℝ =>
          ![(1 + x.2 * a) * Real.cos x.1, (1 + x.2 * a) * Real.sin x.1, x.2 * b] := by
        funext x
        exact par_apply a b x.1 x.2
      rw [e]
      refine continuous_pi fun i => ?_
      fin_cases i
      · show Continuous fun x : ℝ × ℝ => (1 + x.2 * a) * Real.cos x.1
        fun_prop
      · show Continuous fun x : ℝ × ℝ => (1 + x.2 * a) * Real.sin x.1
        fun_prop
      · show Continuous fun x : ℝ × ℝ => x.2 * b
        fun_prop
    exact (isCompact_Icc.prod isCompact_Icc).image hc
  regular := by
    rintro t _ s ⟨hs0, hs1⟩ ⟨c, hc⟩
    rw [dγ, dR] at hc
    have h0 : -Real.sin t + s * (a * -Real.sin t) = c * (a * Real.cos t) := congrFun hc 0
    have h1 : Real.cos t + s * (a * Real.cos t) = c * (a * Real.sin t) := congrFun hc 1
    have h2 : (0 : ℝ) + s * 0 = c * b := congrFun hc 2
    have hc0 : c = 0 := by
      have : c * b = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hb
    subst hc0
    have hρ := rho_pos a b s hab hb hs0 hs1
    have hsin : Real.sin t = 0 := by
      have : (1 + s * a) * Real.sin t = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have hcos : Real.cos t = 0 := by
      have : (1 + s * a) * Real.cos t = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have := Real.sin_sq_add_cos_sq t
    rw [hsin, hcos] at this
    norm_num at this
  transverse := by
    intro t _
    rw [span_eq a b t hab]
    norm_num
  constantWidth := by
    intro t _
    rw [span_eq a b t hab]
    norm_num
  flat := by
    intro t _
    rw [dγ, dR]
    show triple ![-Real.sin t, Real.cos t, 0] ![a * Real.cos t, a * Real.sin t, b]
      ![a * -Real.sin t, a * Real.cos t, 0] = 0
    simp only [triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
    ring
  nonplanar := by
    intro J K hJ hJne hJsub hK hKne hKsub n c hn
    obtain ⟨t0, ht0⟩ := hJne
    obtain ⟨s0, hs0⟩ := hKne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ t0 ht0
    obtain ⟨ε, hε, hball'⟩ := Metric.isOpen_iff.mp hK s0 hs0
    obtain ⟨d, hd⟩ : ∃ d, d = min (δ / 2) 1 := ⟨_, rfl⟩
    have hd0 : 0 < d := by rw [hd]; exact lt_min (by linarith) one_pos
    have hd1 : d ≤ 1 := by rw [hd]; exact min_le_right _ _
    have hdδ : d < δ := by
      have : d ≤ δ / 2 := by rw [hd]; exact min_le_left _ _
      linarith
    have htp : t0 + d ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hd0, hdδ])
    have htm : t0 - d ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hd0, hdδ])
    have hs1 : s0 + ε / 2 ∈ K := hball' (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : s0 + ε / 2 - s0 = ε / 2 := by ring
      rw [this, abs_of_pos (by linarith)]
      linarith)
    have e1 := hn t0 ht0 s0 hs0
    have e2 := hn (t0 + d) htp s0 hs0
    have e3 := hn (t0 - d) htm s0 hs0
    have e4 := hn t0 ht0 (s0 + ε / 2) hs1
    rw [par_apply, dot_vec] at e1 e2 e3 e4
    rw [Real.cos_add, Real.sin_add] at e2
    rw [Real.cos_sub, Real.sin_sub] at e3
    have hs0' := hKsub hs0
    have hρ := rho_pos a b s0 hab hb hs0'.1.le hs0'.2.le
    have hpi := Real.pi_gt_three
    have hsd : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
    have hcd : Real.cos d < 1 := by
      have := Real.sin_sq_add_cos_sq d
      nlinarith [Real.cos_le_one d]
    have hT0 := Real.sin_sq_add_cos_sq t0
    generalize Real.cos t0 = c0 at *
    generalize Real.sin t0 = S0 at *
    generalize Real.cos d = cd at *
    generalize Real.sin d = sd at *
    have hA : n 0 * S0 - n 1 * c0 = 0 := by
      have : (2 * (1 + s0 * a) * sd) * (n 0 * S0 - n 1 * c0) = 0 := by linear_combination e3 - e2
      rcases mul_eq_zero.mp this with h | h
      · have : 0 < 2 * (1 + s0 * a) * sd := by positivity
        linarith
      · exact h
    have hB : n 0 * c0 + n 1 * S0 = 0 := by
      have : (2 * (1 + s0 * a) * (cd - 1)) * (n 0 * c0 + n 1 * S0) = 0 := by
        linear_combination e2 + e3 - 2 * e1
      rcases mul_eq_zero.mp this with h | h
      · have : 2 * (1 + s0 * a) * (cd - 1) < 0 := by nlinarith
        linarith
      · exact h
    have hn0 : n 0 = 0 := by linear_combination c0 * hB + S0 * hA - (n 0) * hT0
    have hn1 : n 1 = 0 := by linear_combination S0 * hB - c0 * hA - (n 1) * hT0
    have hn2 : n 2 = 0 := by
      rw [hn0, hn1] at e1 e4
      have : n 2 * (b * (ε / 2)) = 0 := by linear_combination e4 - e1
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · have : b * (ε / 2) ≠ 0 := mul_ne_zero hb (by linarith)
        exact absurd h this
    funext i
    fin_cases i
    · exact hn0
    · exact hn1
    · exact hn2

theorem angle (a b t : ℝ) : rulingAngle (deriv γ t) (R a b t) = Real.pi / 2 := by
  unfold rulingAngle
  rw [dotTr, zero_div, Real.arccos_zero]

end Fab4AR

open Fab4AR OMA.S_arxiv_2104_12382 Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_12382.main) := by
  intro h
  have hsm : ContDiff ℝ ⊤ γ := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · show ContDiff ℝ ⊤ (fun x => Real.cos x)
      exact Real.contDiff_cos
    · show ContDiff ℝ ⊤ (fun x => Real.sin x)
      exact Real.contDiff_sin
    · show ContDiff ℝ ⊤ (fun _ : ℝ => (0 : ℝ))
      exact contDiff_const
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0 := by
    intro t _ h0
    rw [dγ] at h0
    have h1 : -Real.sin t = 0 := congrFun h0 0
    have h2 : Real.cos t = 0 := congrFun h0 1
    have := Real.sin_sq_add_cos_sq t
    have h3 : Real.sin t = 0 := by linarith
    rw [h3, h2] at this
    norm_num at this
  have hpi := Real.pi_pos
  have key := h 1 1 one_pos one_pos γ (fun _ => Real.pi / 2) hsm hne
    (fun t _ => ⟨by positivity, by linarith⟩) (R 0 1) (R (3 / 5) (4 / 5))
    (rib 0 1 (by norm_num) (by norm_num)) (rib (3 / 5) (4 / 5) (by norm_num) (by norm_num))
    (fun t _ => angle 0 1 t) (fun t _ => angle (3 / 5) (4 / 5) t)
  have hmem : parametrization γ (R 0 1) (0, 1) ∈ surface 1 γ (R 0 1) :=
    ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, le_rfl⟩⟩, rfl⟩
  rw [key] at hmem
  obtain ⟨⟨t, s⟩, hx, hxe⟩ := hmem
  simp only [strip, Set.mem_prod, Set.mem_Icc] at hx
  rw [par_apply, par_apply] at hxe
  have h2 : s * (4 / 5) = 1 * 1 := congrFun hxe 2
  linarith [hx.2.2]
