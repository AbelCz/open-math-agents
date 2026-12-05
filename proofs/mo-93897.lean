import OMAStatements.S_mo_93897
import Mathlib

open Filter Set MeasureTheory
open scoped Pointwise symmDiff Topology
open OMA.S_mo_93897

private lemma exLim (a : ℕ → ℝ) (C : ℝ) (h : ∀ n, |a n| ≤ C) (U : Ultrafilter ℕ) :
    ∃ L, Tendsto a (U : Filter ℕ) (𝓝 L) := by
  have hc := isCompact_Icc (a := -C) (b := C)
  obtain ⟨x, _, hx⟩ := hc.ultrafilter_le_nhds (U.map a) (by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.mem_map.mpr (Filter.univ_mem' (fun n => abs_le.mp (h n))))
  exact ⟨x, hx⟩

private lemma integrable_bdd {G : Type*} [MeasurableSpace G] (μ : Measure G) (s : Set G)
    (hs : μ s < ⊤) (f : G → ℝ) (hf : boundedMeasurable f) : IntegrableOn f s μ := by
  obtain ⟨hm, C, hC⟩ := hf
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs⟩
  exact Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)


private lemma diffLe {G : Type*} [MeasurableSpace G] (μ : Measure G) (A B : Set G)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (fA : μ A < ⊤) (fB : μ B < ⊤)
    (f : G → ℝ) (hf : boundedMeasurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    |(∫ x in A, f x ∂μ) - ∫ x in B, f x ∂μ| ≤ C * μ.real (A ∆ B) := by
  have hiA := integrable_bdd μ A fA f hf
  have hiB := integrable_bdd μ B fB f hf
  have fAB : μ (A ∆ B) < ⊤ :=
    lt_of_le_of_lt ((measure_mono (symmDiff_le_sup (a := A) (b := B))).trans (measure_union_le A B))
      (ENNReal.add_lt_top.mpr ⟨fA, fB⟩)
  rw [← integral_indicator hA, ← integral_indicator hB,
    ← integral_sub ((integrable_indicator_iff hA).mpr hiA) ((integrable_indicator_iff hB).mpr hiB)]
  have hAB : MeasurableSet (A ∆ B) := hA.symmDiff hB
  have hg : Integrable (Set.indicator (A ∆ B) (fun _ => C)) μ := by
    rw [integrable_indicator_iff hAB]
    exact integrableOn_const (by exact fAB.ne)
  have key : ‖∫ x, (Set.indicator A f x - Set.indicator B f x) ∂μ‖ ≤
      ∫ x, Set.indicator (A ∆ B) (fun _ => C) x ∂μ :=
    norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall (fun x => by
      have h1 : |f x| ≤ C := by simpa using hC x
      have h2 : 0 ≤ C := (abs_nonneg _).trans h1
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
        simp [Set.indicator, hxA, hxB, Set.mem_symmDiff, h2] <;> first | exact h1 | skip))
  rw [integral_indicator_const _ hAB] at key
  simpa [Real.norm_eq_abs, mul_comm] using key

theorem OMA.solution : type_of% @OMA.S_mo_93897.main := by
  intro G _ _ _ μ _ S hS hF
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have : (U : Filter ℕ).NeBot := inferInstance
  let a : (G → ℝ) → ℕ → ℝ := fun f n => (μ.real (S n))⁻¹ * ∫ x in S n, f x ∂μ
  have hpos : ∀ n, 0 < μ.real (S n) := fun n =>
    ENNReal.toReal_pos (hS n).2.1.ne' (hS n).2.2.ne
  have hbd : ∀ f : G → ℝ, boundedMeasurable f → ∃ C, ∀ n, |a f n| ≤ C := by
    intro f hf
    obtain ⟨hm, C, hC⟩ := hf
    refine ⟨C, fun n => ?_⟩
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S n) (hS n).2.2 (fun x _ => hC x)
    simp only [a, abs_mul, abs_inv, abs_of_pos (hpos n)]
    rw [inv_mul_le_iff₀ (hpos n)]
    simpa [Real.norm_eq_abs, mul_comm] using h1
  let mean : (G → ℝ) → ℝ := fun f => limUnder (U : Filter ℕ) (a f)
  have hT : ∀ f : G → ℝ, boundedMeasurable f → Tendsto (a f) (U : Filter ℕ) (𝓝 (mean f)) := by
    intro f hf
    obtain ⟨C, hC⟩ := hbd f hf
    exact tendsto_nhds_limUnder (exLim (a f) C hC U)
  have hbm : boundedMeasurable (1 : G → ℝ) := ⟨measurable_const, 1, fun x => by simp⟩
  have hadd : ∀ f g : G → ℝ, boundedMeasurable f → boundedMeasurable g → boundedMeasurable (f + g) := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    exact ⟨hf.add hg, C + D, fun x => by
      calc ‖(f + g) x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
        _ ≤ C + D := add_le_add (hC x) (hD x)⟩
  have hsmul : ∀ (c : ℝ) (f : G → ℝ), boundedMeasurable f → boundedMeasurable (c • f) := by
    rintro c f ⟨hf, C, hC⟩
    exact ⟨hf.const_smul c, ‖c‖ * C, fun x => by
      calc ‖(c • f) x‖ = ‖c‖ * ‖f x‖ := by simp [norm_smul]
        _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)⟩
  refine ⟨mean, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∀ n, a 1 n = 1 := by
      intro n
      simp only [a, Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (hpos n).ne'
    exact tendsto_nhds_unique (hT 1 hbm) ((tendsto_const_nhds (x := (1:ℝ))).congr (fun n => (h1 n).symm))
  · intro f g hf hg
    have h1 : ∀ n, a (f + g) n = a f n + a g n := by
      intro n
      simp only [a, Pi.add_apply]
      rw [integral_add (integrable_bdd μ _ (hS n).2.2 f hf) (integrable_bdd μ _ (hS n).2.2 g hg), mul_add]
    exact tendsto_nhds_unique (hT _ (hadd f g hf hg)) (((hT f hf).add (hT g hg)).congr (fun n => (h1 n).symm))
  · intro c f hf
    have h1 : ∀ n, a (c • f) n = c * a f n := by
      intro n
      simp only [a, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul]; ring
    exact tendsto_nhds_unique (hT _ (hsmul c f hf)) (((hT f hf).const_mul c).congr (fun n => (h1 n).symm))
  · intro f hf h0
    exact ge_of_tendsto (hT f hf) (Filter.Eventually.of_forall fun n =>
      mul_nonneg (inv_nonneg.mpr (hpos n).le) (setIntegral_nonneg (hS n).1 (fun x _ => h0 x)))
  · intro g f hf
    obtain ⟨hfm, C, hC⟩ := hf
    have hf' : boundedMeasurable (fun x => f (g * x)) :=
      ⟨hfm.comp (measurable_const_mul g), C, fun x => hC _⟩
    have hmp := measurePreserving_mul_left μ g
    have hemb := (MeasurableEquiv.mulLeft g).measurableEmbedding
    have hcv : ∀ n, ∫ x in S n, f (g * x) ∂μ = ∫ x in g • S n, f x ∂μ := by
      intro n
      have h := hmp.setIntegral_image_emb hemb f (S n)
      have himg : (fun x => g * x) '' S n = g • S n := Set.image_smul (a := g) (t := S n)
      rw [himg] at h
      exact h.symm
    have hgm : ∀ n, MeasurableSet (g • S n) := by
      intro n
      have : (fun x => g * x) '' S n = g • S n := Set.image_smul (a := g) (t := S n)
      rw [← this]
      exact hemb.measurableSet_image.mpr (hS n).1
    have hgf : ∀ n, μ (g • S n) < ⊤ := by
      intro n; rw [measure_smul]; exact (hS n).2.2
    have hb : ∀ n, |a (fun x => f (g * x)) n - a f n| ≤ C * (μ.real ((g • S n) ∆ S n) / μ.real (S n)) := by
      intro n
      have h1 := diffLe μ (g • S n) (S n) (hgm n) (hS n).1 (hgf n) (hS n).2.2 f ⟨hfm, C, hC⟩ C hC
      simp only [a]
      rw [hcv n, ← mul_sub, abs_mul, abs_inv, abs_of_pos (hpos n)]
      calc (μ.real (S n))⁻¹ * |(∫ x in g • S n, f x ∂μ) - ∫ x in S n, f x ∂μ|
          ≤ (μ.real (S n))⁻¹ * (C * μ.real ((g • S n) ∆ S n)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hpos n).le)
        _ = C * (μ.real ((g • S n) ∆ S n) / μ.real (S n)) := by ring
    have hz : Tendsto (fun n => C * (μ.real ((g • S n) ∆ S n) / μ.real (S n))) (U : Filter ℕ) (𝓝 0) := by
      have := ((hF g).const_mul C)
      rw [mul_zero] at this
      exact this.mono_left (Ultrafilter.of_le _)
    have hd : Tendsto (fun n => a (fun x => f (g * x)) n - a f n) (U : Filter ℕ) (𝓝 0) :=
      squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hb n) hz
    have hd2 := (hT _ hf').sub (hT f ⟨hfm, C, hC⟩)
    have := tendsto_nhds_unique hd2 hd
    linarith
  · intro f g hf hg hfg
    have h1 : ∀ n, a f n = a g n := by
      intro n
      simp only [a]
      rw [setIntegral_congr_ae (hS n).1 (by filter_upwards [hfg] with x hx _ using hx)]
    exact tendsto_nhds_unique (hT f hf) ((hT g hg).congr (fun n => (h1 n).symm))
