import OMAStatements.S_mo_501459
import Mathlib

open MeasureTheory

theorem OMA.part1 (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))) (hDb : Bornology.IsBounded D)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → BoundedContinuousFunction ℝ ℝ)
    (hf : AEStronglyMeasurable f μ) (u : Lp ℝ 2 (volume.restrict D)) :
    ∃ y : Ω → Lp ℝ 2 (volume.restrict D),
      (∀ ω, (y ω : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict D]
        fun x => f ω (u x)) ∧ AEStronglyMeasurable y μ := by
  haveI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hDb.measure_lt_top⟩
  have hmem : ∀ g : BoundedContinuousFunction ℝ ℝ,
      MemLp (fun x => g (u x)) 2 (volume.restrict D) := fun g =>
    MemLp.of_bound (g.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ‖g‖
      (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm _)
  have hΦ : Continuous (fun g : BoundedContinuousFunction ℝ ℝ => (hmem g).toLp _) := by
    apply LipschitzWith.continuous
      (K := measureUnivNNReal (volume.restrict D) ^ (2 : ENNReal).toReal⁻¹)
    apply LipschitzWith.of_dist_le_mul
    intro g h
    rw [dist_eq_norm]
    have := Lp.norm_le_of_ae_bound (p := 2) (μ := volume.restrict D)
      (f := (hmem g).toLp _ - (hmem h).toLp _) (C := dist g h) dist_nonneg (by
        filter_upwards [Lp.coeFn_sub ((hmem g).toLp _) ((hmem h).toLp _), (hmem g).coeFn_toLp,
          (hmem h).coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, ← dist_eq_norm]
        exact g.dist_coe_le_dist (u x))
    exact_mod_cast this
  exact ⟨fun ω => (hmem (f ω)).toLp _, fun ω => (hmem (f ω)).coeFn_toLp,
    hΦ.comp_aestronglyMeasurable hf⟩

theorem OMA.lip (s t : ℝ) : |min |s| 1 - min |t| 1| ≤ |s - t| := by
  have h1 := abs_min_sub_min_le_max |s| 1 |t| 1
  have h2 := abs_abs_sub_abs_le_abs_sub s t
  simp only [sub_self, abs_zero] at h1
  exact h1.trans (max_le h2 (abs_nonneg _))

theorem OMA.solution : type_of% @OMA.S_mo_501459.main := by
  refine ⟨fun n D _ hDb Ω _ μ f hf u => OMA.part1 n D hDb Ω μ f hf u, ?_⟩
  intro H
  let g : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t : ℝ => min |t| 1) (by fun_prop) 1 (by
      intro t
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _)
  have hg : ∀ t, g t = min |t| 1 := fun t => rfl
  have hDb : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := Metric.isBounded_ball
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hDb.measure_lt_top⟩
  have hne : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩).ne'
  haveI : (ae (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))).NeBot :=
    ae_neBot.2 hne
  have H2 := H 1 (Metric.ball 0 1) Metric.isOpen_ball hDb Unit (Measure.dirac ()) (fun _ => g)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ => ⟨1, fun u v => by
      rw [ENNReal.ofReal_one, one_mul]
      apply eLpNorm_mono
      intro x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hg, hg]
      exact OMA.lip _ _⟩)
  obtain ⟨-, a, b, hab⟩ := H2.exists
  set c1 := Lp.const 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) (1 : ℝ) with hc1
  have E0 := hab 0
  have E1 := hab c1
  have E2 := hab ((2 : ℝ) • c1)
  rw [map_zero] at E0
  rw [map_smul] at E2
  have hex : ∃ x : EuclideanSpace ℝ (Fin 1), g 0 = a x ∧ g 1 = a x + b c1 x ∧ g 2 = a x + 2 * b c1 x := by
    apply Filter.Eventually.exists (f := ae (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)))
    filter_upwards [E0, E1, E2, Lp.coeFn_zero ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)),
      Lp.coeFn_const (p := 2) (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) (1 : ℝ),
      Lp.coeFn_smul (2 : ℝ) c1, Lp.coeFn_smul (2 : ℝ) (b c1)] with x e0 e1 e2 z0 z1 z2 z3
    simp only [z0, Pi.zero_apply, add_zero] at e0
    rw [hc1, z1] at e1
    rw [z2, z3, Pi.smul_apply, Pi.smul_apply, hc1, z1] at e2
    simp only [Function.const_apply, smul_eq_mul, mul_one] at e1 e2
    exact ⟨e0, e1, e2⟩
  obtain ⟨x, h0, h1, h2⟩ := hex
  rw [hg] at h0 h1 h2
  norm_num at h0 h1 h2
  linarith
