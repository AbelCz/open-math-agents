import OMAStatements.S_mo_330682
import Mathlib

open Filter Topology MeasureTheory

lemma son18_L1 (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (z : ℝ) (hz : u z ≠ 0) :
    DifferentiableAt ℝ (fun w => |u w|) z ∧ DifferentiableAt ℝ (deriv (fun w => |u w|)) z := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv u) := by
    have := (contDiff_succ_iff_deriv (n := 1)).1 (by norm_num; exact hu)
    exact (this.2.2).differentiable (by norm_num)
  have hc : ContinuousAt u z := (hd z).continuousAt
  rcases lt_or_gt_of_ne hz with h | h
  · have hev : (fun w => |u w|) =ᶠ[𝓝 z] fun w => -u w := by
      filter_upwards [hc.eventually (gt_mem_nhds h)] with w hw
      rw [abs_of_neg hw]
    refine ⟨(hd z).neg.congr_of_eventuallyEq hev, ?_⟩
    have := hev.deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ this
    have : deriv (fun w => -u w) = fun w => -deriv u w := by
      funext w; exact deriv.neg
    rw [this]; exact (hd' z).neg
  · have hev : (fun w => |u w|) =ᶠ[𝓝 z] fun w => u w := by
      filter_upwards [hc.eventually (lt_mem_nhds h)] with w hw
      rw [abs_of_pos hw]
    refine ⟨(hd z).congr_of_eventuallyEq hev, ?_⟩
    exact (hd' z).congr_of_eventuallyEq hev.deriv

lemma son18_d1 (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (deriv u) := by
  have := (contDiff_succ_iff_deriv (n := 1)).1 (by norm_num; exact hu)
  exact this.2.2

lemma son18_L3 (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (z : ℝ) (h0 : u z = 0) (h1 : deriv u z = 0)
    (h2 : 0 < deriv (deriv u) z) : ∀ᶠ w in 𝓝 z, 0 ≤ u w := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd1 := son18_d1 u hu
  have hd' : Differentiable ℝ (deriv u) := hd1.differentiable (by norm_num)
  have hc2 : Continuous (deriv (deriv u)) := hd1.continuous_deriv le_rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc2.continuousAt.eventually (lt_mem_nhds h2))
  filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
  have hpos : ∀ v ∈ Metric.ball z δ, 0 < deriv (deriv u) v := fun v hv => hball hv
  have hmono : StrictMonoOn (deriv u) (Metric.ball z δ) := by
    apply strictMonoOn_of_deriv_pos (convex_ball z δ) hd'.continuous.continuousOn
    intro v hv
    rw [Metric.isOpen_ball.interior_eq] at hv
    exact hpos v hv
  have hz : z ∈ Metric.ball z δ := Metric.mem_ball_self hδ
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw
  rcases le_total z w with hzw | hwz
  · have hsub : ∀ v ∈ Set.Icc z w, v ∈ Metric.ball z δ := by
      intro v hv
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, hv.2, hw.1, hw.2]
    have hm : MonotoneOn u (Set.Icc z w) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc z w) hd.continuous.continuousOn
        (hd.differentiableOn)
      intro v hv
      rw [interior_Icc] at hv
      have := hmono.monotoneOn (hsub z ⟨le_rfl, hzw⟩) (hsub v ⟨hv.1.le, hv.2.le⟩) hv.1.le
      rw [h1] at this
      exact this
    have := hm ⟨le_rfl, hzw⟩ ⟨hzw, le_rfl⟩ hzw
    rw [h0] at this
    exact this
  · have hsub : ∀ v ∈ Set.Icc w z, v ∈ Metric.ball z δ := by
      intro v hv
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, hv.2, hw.1, hw.2]
    have hm : AntitoneOn u (Set.Icc w z) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc w z) hd.continuous.continuousOn
        (hd.differentiableOn)
      intro v hv
      rw [interior_Icc] at hv
      have := hmono.monotoneOn (hsub v ⟨hv.1.le, hv.2.le⟩) (hsub z ⟨hwz, le_rfl⟩) hv.2.le
      rw [h1] at this
      exact this
    have := hm ⟨le_rfl, hwz⟩ ⟨hwz, le_rfl⟩ hwz
    rw [h0] at this
    exact this

lemma son18_zero_deriv (u : ℝ → ℝ) (w : ℝ) (hw : u w = 0) : deriv (fun v => |u v|) w = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall (fun v => by simp [hw])

lemma son18_claimA (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (w : ℝ) :
    |deriv (fun v => |u v|) w| ≤ |deriv u w| := by
  by_cases hw : u w = 0
  · rw [son18_zero_deriv u w hw]; simp
  · have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
    have hc : ContinuousAt u w := (hd w).continuousAt
    rcases lt_or_gt_of_ne hw with h | h
    · have hev : (fun v => |u v|) =ᶠ[𝓝 w] fun v => -u v := by
        filter_upwards [hc.eventually (gt_mem_nhds h)] with v hv
        rw [abs_of_neg hv]
      have hn : deriv (fun v => -u v) w = -deriv u w := deriv.neg
      rw [hev.deriv_eq, hn, abs_neg]
    · have hev : (fun v => |u v|) =ᶠ[𝓝 w] fun v => u v := by
        filter_upwards [hc.eventually (lt_mem_nhds h)] with v hv
        rw [abs_of_pos hv]
      rw [hev.deriv_eq]

lemma son18_L2 (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (z : ℝ) (h0 : u z = 0) (h1 : deriv u z = 0) :
    DifferentiableAt ℝ (fun w => |u w|) z ∧ DifferentiableAt ℝ (deriv (fun w => |u w|)) z := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd1 := son18_d1 u hu
  have hd' : Differentiable ℝ (deriv u) := hd1.differentiable (by norm_num)
  have hder : HasDerivAt u 0 z := by simpa [h1] using (hd z).hasDerivAt
  have hlit : (fun w => u w) =o[𝓝 z] (fun w => w - z) := by
    have := hasDerivAt_iff_isLittleO.1 hder
    simpa [h0] using this
  have hP1 : DifferentiableAt ℝ (fun w => |u w|) z := by
    have : HasDerivAt (fun w => |u w|) 0 z := by
      rw [hasDerivAt_iff_isLittleO]
      have := hlit.norm_left
      simpa [h0] using this
    exact this.differentiableAt
  refine ⟨hP1, ?_⟩
  have hz0 : deriv (fun w => |u w|) z = 0 := son18_zero_deriv u z h0
  by_cases hd2 : deriv (deriv u) z = 0
  · have hder2 : HasDerivAt (deriv u) 0 z := by simpa [hd2] using (hd' z).hasDerivAt
    have hlit2 : (fun w => deriv u w) =o[𝓝 z] (fun w => w - z) := by
      have := hasDerivAt_iff_isLittleO.1 hder2
      simpa [h1] using this
    have hbig : (fun w => deriv (fun v => |u v|) w) =O[𝓝 z] (fun w => deriv u w) := by
      apply Asymptotics.IsBigO.of_bound 1
      exact Filter.Eventually.of_forall (fun w => by simpa using son18_claimA u hu w)
    have : HasDerivAt (deriv (fun w => |u w|)) 0 z := by
      rw [hasDerivAt_iff_isLittleO]
      have := hbig.trans_isLittleO hlit2
      simpa [hz0] using this
    exact this.differentiableAt
  · rcases lt_or_gt_of_ne hd2 with hneg | hpos
    · have hu' : ContDiff ℝ 2 (fun w => -u w) := hu.neg
      have hnd : deriv (deriv (fun w => -u w)) z = - deriv (deriv u) z := by
        have : deriv (fun w => -u w) = fun w => -deriv u w := by funext w; exact deriv.neg
        rw [this]; exact deriv.neg
      have hev := son18_L3 (fun w => -u w) hu' z (by simp [h0]) (by simp [h1])
        (by rw [hnd]; linarith)
      have hev2 : (fun w => |u w|) =ᶠ[𝓝 z] fun w => -u w := by
        filter_upwards [hev] with w hw
        rw [abs_of_nonpos (by linarith)]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev2.deriv
      have : deriv (fun w => -u w) = fun w => -deriv u w := by funext w; exact deriv.neg
      rw [this]; exact (hd' z).neg
    · have hev := son18_L3 u hu z h0 h1 hpos
      have hev2 : (fun w => |u w|) =ᶠ[𝓝 z] fun w => u w := by
        filter_upwards [hev] with w hw
        rw [abs_of_nonneg hw]
      exact (hd' z).congr_of_eventuallyEq hev2.deriv

lemma son18_count (g : ℝ → ℝ) (hg : Differentiable ℝ g) (t : ℝ) :
    {z | g z = t ∧ deriv g z ≠ 0}.Countable := by
  have hdisc : IsDiscrete {z | g z = t ∧ deriv g z ≠ 0} := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    rw [inf_principal_eq_bot]
    have := (hg x).hasDerivAt.eventually_ne (c := t) hx.2
    filter_upwards [this] with z hz hzS
    exact hz hzS.1
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc

theorem OMA.solution : type_of% @OMA.S_mo_330682.main := by
  intro n f hf hpos _ _ x a c hc h
  have hL : ContDiff ℝ 3 (fun t => Real.log (f t)) := hf.log (fun t => (hpos t).ne')
  have hg : ContDiff ℝ 3 (fun z : ℝ => Real.log (f (x + c * z)) - Real.log (f x)) :=
    (hL.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).sub contDiff_const
  have hS : Continuous (fun y : Fin n → ℝ => ∑ i, (Real.log (f (y i)) - Real.log (f (a i)))) := by
    apply continuous_finsetSum
    intro i _
    exact ((hL.continuous.comp (continuous_apply i))).sub continuous_const
  set g : ℝ → ℝ := fun z => Real.log (f (x + c * z)) - Real.log (f x) with hgdef
  set S : (Fin n → ℝ) → ℝ := fun y => ∑ i, (Real.log (f (y i)) - Real.log (f (a i))) with hSdef
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hgc : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hhdef : ∀ y z, h y z = |Real.exp (g z + S y) - 1| := fun y z => rfl
  have hNm : MeasurableSet {p : ℝ × (Fin n → ℝ) | g p.1 + S p.2 = 0 ∧ deriv g p.1 ≠ 0} :=
    (isClosed_eq (hg.continuous.comp continuous_fst |>.add (hS.comp continuous_snd))
      continuous_const).measurableSet.inter
      (isOpen_ne_fun (hgc.comp continuous_fst) continuous_const).measurableSet
  refine ⟨{p | g p.1 + S p.2 = 0 ∧ deriv g p.1 ≠ 0}, hNm, ?_, ?_⟩
  · rw [Measure.prod_apply_symm hNm]
    have : ∀ y : Fin n → ℝ, volume ((fun z : ℝ => (z, y)) ⁻¹'
        {p : ℝ × (Fin n → ℝ) | g p.1 + S p.2 = 0 ∧ deriv g p.1 ≠ 0}) = 0 := by
      intro y
      apply Set.Countable.measure_zero
      refine (son18_count g hgd (-S y)).mono ?_
      intro z hz
      exact ⟨by have := hz.1; simp only at this; linarith, hz.2⟩
    rw [lintegral_congr this]
    simp
  · intro p hp
    have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
    have hu : ContDiff ℝ 2 (fun w => Real.exp (g w + S p.2) - 1) :=
      ((hg2.add contDiff_const).exp).sub contDiff_const
    show DifferentiableAt ℝ (fun w => |Real.exp (g w + S p.2) - 1|) p.1 ∧
      DifferentiableAt ℝ (deriv (fun w => |Real.exp (g w + S p.2) - 1|)) p.1
    by_cases hz : g p.1 + S p.2 = 0
    · have hg0 : deriv g p.1 = 0 := by
        by_contra hne
        exact hp ⟨hz, hne⟩
      apply son18_L2 _ hu
      · simp [hz]
      · have : HasDerivAt (fun w => Real.exp (g w + S p.2) - 1)
            (Real.exp (g p.1 + S p.2) * deriv g p.1) p.1 :=
          (((hgd p.1).hasDerivAt.add_const (S p.2)).exp).sub_const 1
        rw [this.deriv, hg0, mul_zero]
    · apply son18_L1 _ hu
      intro h0
      apply hz
      have := Real.exp_eq_one_iff (g p.1 + S p.2) |>.1 (by linarith)
      exact this
