import OMAStatements.S_mo_495234

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_495234

lemma son56_part1 : ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
        (γ μ ν : Measure X), IsProbabilityMeasure γ → inOrbit γ μ → inOrbit γ ν →
        wassersteinInfinity μ ν ≤ homeomorphismDistance μ ν := by
  intro X _ _ _ γ μ ν _ _ _
  unfold homeomorphismDistance
  refine le_iInf fun h => le_iInf fun hh => ?_
  unfold wassersteinInfinity
  letI : MeasurableSpace (X × X) := borel (X × X)
  haveI : BorelSpace (X × X) := ⟨rfl⟩
  have hc : Continuous (fun x : X => (x, h x)) := continuous_id.prodMk h.continuous
  have hm : Measurable (fun x : X => (x, h x)) := hc.measurable
  refine (iInf₂_le (Measure.map (fun x : X => (x, h x)) μ) ?_).trans ?_
  · constructor
    · rw [Measure.map_map continuous_fst.measurable hm]
      exact Measure.map_id
    · rw [Measure.map_map continuous_snd.measurable hm]
      exact hh.2
  · rw [essSup_map_measure]
    · refine essSup_le_iSup.trans ?_
      refine iSup_mono fun x => ?_
      simp [edist_comm]
    · exact ((continuous_fst.edist continuous_snd).measurable).aemeasurable
    · exact hm.aemeasurable

def son56_P0 : UnitCircle := ⟨1, by simp⟩
def son56_P1 : UnitCircle := ⟨Complex.I, by simp⟩
def son56_P2 : UnitCircle := ⟨-1, by simp⟩
def son56_P3 : UnitCircle := ⟨-Complex.I, by simp⟩

noncomputable def son56_mu : Measure UnitCircle :=
  (10:ℝ≥0∞)⁻¹ • ((4:ℝ≥0∞) • Measure.dirac son56_P0 + (3:ℝ≥0∞) • Measure.dirac son56_P1 +
    (2:ℝ≥0∞) • Measure.dirac son56_P2 + (1:ℝ≥0∞) • Measure.dirac son56_P3)

noncomputable def son56_nu : Measure UnitCircle :=
  (10:ℝ≥0∞)⁻¹ • ((2:ℝ≥0∞) • Measure.dirac son56_P0 + (1:ℝ≥0∞) • Measure.dirac son56_P1 +
    (4:ℝ≥0∞) • Measure.dirac son56_P2 + (3:ℝ≥0∞) • Measure.dirac son56_P3)

noncomputable def son56_neg : UnitCircle ≃ₜ UnitCircle where
  toFun x := ⟨-x.1, by simp⟩
  invFun x := ⟨-x.1, by simp⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma son56_mu_prob : IsProbabilityMeasure son56_mu := by
  constructor
  simp [son56_mu]
  have : (10:ℝ≥0∞)⁻¹ * 4 + 10⁻¹ * 3 + 10⁻¹ * 2 + 10⁻¹ = 10⁻¹ * 10 := by ring
  rw [this]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma son56_neg0 : son56_neg son56_P0 = son56_P2 := Subtype.ext (by simp [son56_neg, son56_P0, son56_P2])
lemma son56_neg1 : son56_neg son56_P1 = son56_P3 := Subtype.ext (by simp [son56_neg, son56_P1, son56_P3])
lemma son56_neg2 : son56_neg son56_P2 = son56_P0 := Subtype.ext (by simp [son56_neg, son56_P0, son56_P2])
lemma son56_neg3 : son56_neg son56_P3 = son56_P1 := Subtype.ext (by simp [son56_neg, son56_P1, son56_P3])

lemma son56_orbit : inOrbit son56_mu son56_nu := by
  refine ⟨son56_neg, ⟨Set.univ, isCompact_univ, fun x hx => absurd (Set.mem_univ x) hx⟩, ?_⟩
  have hm : Measurable (son56_neg : UnitCircle → UnitCircle) := son56_neg.continuous.measurable
  simp only [son56_mu, son56_nu, Measure.map_smul, Measure.map_add _ _ hm, Measure.map_dirac' hm,
    son56_neg0, son56_neg1, son56_neg2, son56_neg3]
  module

lemma son56_smul_le {x : UnitCircle} {a b : ℝ≥0∞} (h : a ≤ b) :
    a • Measure.dirac x ≤ b • Measure.dirac x := by
  rw [Measure.le_iff]
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left h _

lemma son56_cle (c : ℝ≥0∞) {m n : Measure UnitCircle} (h : m ≤ n) : c • m ≤ c • n := by
  rw [Measure.le_iff]
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_right (h s) c |> fun h => by simpa [mul_comm] using h

lemma son56_ac1 : son56_mu ≪ son56_nu := by
  have : son56_mu ≤ (3:ℝ≥0∞) • son56_nu := by
    have e : (3:ℝ≥0∞) • son56_nu = (10:ℝ≥0∞)⁻¹ • ((6:ℝ≥0∞) • Measure.dirac son56_P0 + (3:ℝ≥0∞) • Measure.dirac son56_P1 +
      (12:ℝ≥0∞) • Measure.dirac son56_P2 + (9:ℝ≥0∞) • Measure.dirac son56_P3) := by
      simp only [son56_nu]; module
    rw [e, son56_mu]
    refine son56_cle _ ?_
    refine add_le_add (add_le_add (add_le_add (son56_smul_le ?_) (son56_smul_le ?_)) (son56_smul_le ?_)) (son56_smul_le ?_) <;> norm_num
  exact Measure.absolutelyContinuous_of_le_smul this

lemma son56_ac2 : son56_nu ≪ son56_mu := by
  have : son56_nu ≤ (3:ℝ≥0∞) • son56_mu := by
    have e : (3:ℝ≥0∞) • son56_mu = (10:ℝ≥0∞)⁻¹ • ((12:ℝ≥0∞) • Measure.dirac son56_P0 + (9:ℝ≥0∞) • Measure.dirac son56_P1 +
      (6:ℝ≥0∞) • Measure.dirac son56_P2 + (3:ℝ≥0∞) • Measure.dirac son56_P3) := by
      simp only [son56_mu]; module
    rw [e, son56_nu]
    refine son56_cle _ ?_
    refine add_le_add (add_le_add (add_le_add (son56_smul_le ?_) (son56_smul_le ?_)) (son56_smul_le ?_)) (son56_smul_le ?_) <;> norm_num
  exact Measure.absolutelyContinuous_of_le_smul this

lemma son56_ne01 : son56_P0 ≠ son56_P1 := fun h => by
  have := congrArg Subtype.val h; simp [son56_P0, son56_P1, Complex.ext_iff] at this
lemma son56_ne02 : son56_P0 ≠ son56_P2 := fun h => by
  have := congrArg Subtype.val h; simp [son56_P0, son56_P2, Complex.ext_iff] at this; linarith
lemma son56_ne03 : son56_P0 ≠ son56_P3 := fun h => by
  have := congrArg Subtype.val h; simp [son56_P0, son56_P3, Complex.ext_iff] at this
lemma son56_ne12 : son56_P1 ≠ son56_P2 := fun h => by
  have := congrArg Subtype.val h; simp [son56_P1, son56_P2, Complex.ext_iff] at this
lemma son56_ne13 : son56_P1 ≠ son56_P3 := fun h => by
  have := congrArg Subtype.val h; simp [son56_P1, son56_P3, Complex.ext_iff] at this; linarith
lemma son56_ne23 : son56_P2 ≠ son56_P3 := fun h => by
  have := congrArg Subtype.val h; simp [son56_P2, son56_P3, Complex.ext_iff] at this

lemma son56_mu_single : son56_mu {son56_P0} = (10:ℝ≥0∞)⁻¹ * 4 := by
  simp [son56_mu, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    son56_ne01.symm, son56_ne02.symm, son56_ne03.symm]

lemma son56_nu_single (y : UnitCircle) : son56_nu {y} = (10:ℝ≥0∞)⁻¹ *
    (2 * (if son56_P0 = y then 1 else 0) + 1 * (if son56_P1 = y then 1 else 0) +
     4 * (if son56_P2 = y then 1 else 0) + 3 * (if son56_P3 = y then 1 else 0)) := by
  simp [son56_nu, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply]
  split_ifs <;> ring

lemma son56_h0 (h : UnitCircle ≃ₜ UnitCircle) (hh : Measure.map h son56_mu = son56_nu) :
    h son56_P0 = son56_P2 := by
  have h1 : son56_nu {h son56_P0} = (10:ℝ≥0∞)⁻¹ * 4 := by
    rw [← hh, Measure.map_apply h.continuous.measurable (measurableSet_singleton _)]
    have : h ⁻¹' {h son56_P0} = {son56_P0} := by
      ext x; simp [h.injective.eq_iff]
    rw [this, son56_mu_single]
  rw [son56_nu_single] at h1
  have key : ∀ k : ℝ≥0∞, (10:ℝ≥0∞)⁻¹ * k = 10⁻¹ * 4 → k = 4 := fun k hk =>
    (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 hk
  have h2 := key _ h1
  by_contra hne
  generalize h son56_P0 = y at h2 hne
  have hne' : ¬ son56_P2 = y := fun e => hne e.symm
  rw [if_neg hne'] at h2
  by_cases a : son56_P0 = y
  · rw [if_pos a] at h2
    have hb : ¬ son56_P1 = y := fun e => son56_ne01 (a.trans e.symm)
    have hc : ¬ son56_P3 = y := fun e => son56_ne03 (a.trans e.symm)
    rw [if_neg hb, if_neg hc] at h2
    norm_num at h2
  · rw [if_neg a] at h2
    by_cases b : son56_P1 = y
    · rw [if_pos b] at h2
      have hc : ¬ son56_P3 = y := fun e => son56_ne13 (b.trans e.symm)
      rw [if_neg hc] at h2
      norm_num at h2
    · rw [if_neg b] at h2
      by_cases c : son56_P3 = y
      · rw [if_pos c] at h2
        norm_num at h2
      · rw [if_neg c] at h2
        norm_num at h2

lemma son56_norm_le (z : ℂ) (h : z.re ^ 2 + z.im ^ 2 ≤ 9 / 4) : ‖z‖ ≤ 3 / 2 := by
  have h1 := Complex.sq_norm z
  rw [Complex.normSq_apply] at h1
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg z]

lemma son56_d03 : dist son56_P0 son56_P3 ≤ 3 / 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  apply son56_norm_le
  simp [son56_P0, son56_P3]; norm_num

lemma son56_d12 : dist son56_P1 son56_P2 ≤ 3 / 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  apply son56_norm_le
  simp [son56_P1, son56_P2]; norm_num

lemma son56_d20 : dist son56_P2 son56_P0 = 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  simp [son56_P2, son56_P0]
  norm_num

lemma son56_homeo_ge : ENNReal.ofReal 2 ≤ homeomorphismDistance son56_mu son56_nu := by
  unfold homeomorphismDistance
  refine le_iInf fun h => le_iInf fun hh => ?_
  refine le_iSup_of_le son56_P0 ?_
  rw [son56_h0 h hh.2, edist_dist, son56_d20]

lemma son56_W_le : wassersteinInfinity son56_mu son56_nu ≤ ENNReal.ofReal (3 / 2) := by
  unfold wassersteinInfinity
  letI : MeasurableSpace (UnitCircle × UnitCircle) := borel (UnitCircle × UnitCircle)
  haveI : BorelSpace (UnitCircle × UnitCircle) := ⟨rfl⟩
  let π : Measure (UnitCircle × UnitCircle) := (10:ℝ≥0∞)⁻¹ •
    ((2:ℝ≥0∞) • Measure.dirac (son56_P0, son56_P0) + (2:ℝ≥0∞) • Measure.dirac (son56_P0, son56_P3) +
     (1:ℝ≥0∞) • Measure.dirac (son56_P1, son56_P1) + (2:ℝ≥0∞) • Measure.dirac (son56_P1, son56_P2) +
     (2:ℝ≥0∞) • Measure.dirac (son56_P2, son56_P2) + (1:ℝ≥0∞) • Measure.dirac (son56_P3, son56_P3))
  have hf : Measurable (Prod.fst : UnitCircle × UnitCircle → UnitCircle) := continuous_fst.measurable
  have hs : Measurable (Prod.snd : UnitCircle × UnitCircle → UnitCircle) := continuous_snd.measurable
  have m1 : π.map Prod.fst = son56_mu := by
    simp only [π, son56_mu, Measure.map_smul, Measure.map_add _ _ hf, Measure.map_dirac' hf]
    module
  have m2 : π.map Prod.snd = son56_nu := by
    simp only [π, son56_nu, Measure.map_smul, Measure.map_add _ _ hs, Measure.map_dirac' hs]
    module
  refine (iInf₂_le π ⟨m1, m2⟩).trans ?_
  · have hae : ∀ᵐ p ∂π, edist p.1 p.2 ≤ ENNReal.ofReal (3/2) := by
      rw [ae_iff]
      have hmeas : MeasurableSet {p : UnitCircle × UnitCircle | ¬ edist p.1 p.2 ≤ ENNReal.ofReal (3/2)} :=
        (isClosed_le (continuous_fst.edist continuous_snd) continuous_const).measurableSet.compl
      have hd : ∀ a b : UnitCircle, dist a b ≤ 3/2 → edist a b ≤ ENNReal.ofReal (3/2) := by
        intro a b h; rw [edist_dist]; exact ENNReal.ofReal_le_ofReal h
      have h03 := hd _ _ son56_d03
      have h12 := hd _ _ son56_d12
      simp only [π]
      simp [Measure.dirac_apply' _ hmeas, Set.indicator_apply]
      exact ⟨h03, h12⟩
    exact essSup_le_of_ae_le _ hae

lemma son56_part2 : ∃ γ μ ν : Measure UnitCircle, IsProbabilityMeasure γ ∧ inOrbit γ μ ∧ inOrbit γ ν ∧
      μ ≪ ν ∧ ν ≪ μ ∧ wassersteinInfinity μ ν < homeomorphismDistance μ ν := by
  refine ⟨son56_mu, son56_mu, son56_nu, son56_mu_prob, ?_, son56_orbit, son56_ac1, son56_ac2, ?_⟩
  · refine ⟨Homeomorph.refl _, ⟨Set.univ, isCompact_univ, fun x hx => absurd (Set.mem_univ x) hx⟩, ?_⟩
    exact Measure.map_id
  · calc wassersteinInfinity son56_mu son56_nu ≤ ENNReal.ofReal (3 / 2) := son56_W_le
      _ < ENNReal.ofReal 2 := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
      _ ≤ _ := son56_homeo_ge

end OMA.S_mo_495234

theorem OMA.solution : type_of% @OMA.S_mo_495234.main :=
  ⟨OMA.S_mo_495234.son56_part1, OMA.S_mo_495234.son56_part2⟩
