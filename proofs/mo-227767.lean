import OMAStatements.S_mo_227767
import Mathlib

open MeasureTheory Set
open scoped unitInterval

theorem vol_ball_I (x : I) (r : ℝ) :
    volume (Metric.ball x r) = volume (Metric.ball (x : ℝ) r ∩ Icc (0:ℝ) 1) := by
  have : Metric.ball x r = Subtype.val ⁻¹' (Metric.ball (x : ℝ) r) := by
    ext y; simp [Metric.mem_ball, Subtype.dist_eq]
  rw [this]
  rw [show (volume : Measure I) = Measure.comap Subtype.val volume from rfl]
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  congr 1
  ext z; simp [Subtype.exists]

theorem OMA.solution : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨c, hc, h⟩
  have hc0 : 0 < c := by linarith
  set r : ℝ := (1 + c) / (4 * c) with hr
  have hr1 : 2 * r * c = (1 + c) / 2 := by rw [hr]; field_simp; ring
  have hr2 : r < 1 / 2 := by
    rw [hr, div_lt_iff₀ (by positivity)]; linarith
  have hr3 : 1 / 4 < r := by
    rw [hr, lt_div_iff₀ (by positivity)]; linarith
  have hd : Metric.diam (Icc (0 : ℝ) 1) = 1 := by
    rw [Real.diam_Icc (by norm_num)]; norm_num
  have h0 := h ⟨1/2, by constructor <;> norm_num⟩ r (by linarith) (by rw [hd]; linarith)
  rw [vol_ball_I, vol_ball_I] at h0
  have e1 : Metric.ball ((⟨1/2, by constructor <;> norm_num⟩ : I) : ℝ) r ∩ Icc (0:ℝ) 1 = Ioo (1/2 - r) (1/2 + r) := by
    ext z; simp only [mem_inter_iff, Real.ball_eq_Ioo, mem_Ioo, mem_Icc]
    constructor
    · rintro ⟨h1, -⟩; exact h1
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
  have e2 : Metric.ball ((⟨1/2, by constructor <;> norm_num⟩ : I) : ℝ) (2 * r) ∩ Icc (0:ℝ) 1 = Icc 0 1 := by
    ext z; simp only [mem_inter_iff, Real.ball_eq_Ioo, mem_Ioo, mem_Icc]
    constructor
    · rintro ⟨-, h2⟩; exact h2
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  rw [e1, e2, Real.volume_Ioo, Real.volume_Icc] at h0
  simp only [sub_zero, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1)] at h0
  rw [ENNReal.toReal_ofReal (by linarith)] at h0
  nlinarith
