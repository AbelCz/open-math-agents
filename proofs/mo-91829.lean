import OMAStatements.S_mo_91829
import Mathlib

namespace Son91
open MeasureTheory Set

noncomputable def nu (a b : ℝ) (f : ℝ → ℝ) : Measure ℝ := (volume.restrict (Ioc a b)).map f

noncomputable def G (a b m : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {y | m ≤ y ∧ ENNReal.ofReal (x - a) ≤ nu a b f (Iic y)}

variable {a b : ℝ} {f : ℝ → ℝ}

lemma aem (hab : a < b) (hc : ContinuousOn f (Icc a b)) :
    AEMeasurable f (volume.restrict (Ioc a b)) :=
  (hc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc

lemma nu_apply (hab : a < b) (hc : ContinuousOn f (Icc a b)) (y : ℝ) :
    nu a b f (Iic y) = volume (f ⁻¹' Iic y ∩ Ioc a b) := by
  unfold nu
  rw [Measure.map_apply_of_aemeasurable (aem hab hc) measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioc]

instance (a b : ℝ) (f : ℝ → ℝ) : IsFiniteMeasure (nu a b f) := by
  unfold nu
  infer_instance

lemma nu_le (hab : a < b) (hc : ContinuousOn f (Icc a b)) (y : ℝ) :
    nu a b f (Iic y) ≤ ENNReal.ofReal (b - a) := by
  rw [nu_apply hab hc]
  calc _ ≤ volume (Ioc a b) := measure_mono inter_subset_right
    _ = _ := Real.volume_Ioc

lemma rc (y : ℝ) (c : ENNReal) (hc : ∀ ε > 0, c ≤ nu a b f (Iic (y + ε))) :
    c ≤ nu a b f (Iic y) := by
  have h1 : Iic y = ⋂ n : ℕ, Iic (y + 1 / ((n : ℝ) + 1)) := by
    ext z
    simp only [mem_Iic, mem_iInter]
    constructor
    · intro hz n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro h
      by_contra hlt
      push_neg at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := h n
      linarith
  have h2 : nu a b f (Iic y) = ⨅ n : ℕ, nu a b f (Iic (y + 1 / ((n : ℝ) + 1))) := by
    rw [h1]
    refine Antitone.measure_iInter ?_ (fun n => nullMeasurableSet_Iic) ⟨0, measure_ne_top _ _⟩
    intro n m hnm
    refine Iic_subset_Iic.2 ?_
    have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
    linarith
  rw [h2]
  exact le_iInf fun n => hc _ (by positivity)

section main
variable (hab : a < b) (hc : ContinuousOn f (Icc a b))
include hab hc

lemma lower {m : ℝ} (hm : m = sInf (f '' Icc a b)) {z : ℝ} (hz : z ∈ Icc a b) : m ≤ f z := by
  rw [hm]
  exact csInf_le ((isCompact_Icc.image_of_continuousOn hc).bddBelow) ⟨z, hz, rfl⟩

lemma upper {M : ℝ} (hM : M = sSup (f '' Icc a b)) {z : ℝ} (hz : z ∈ Icc a b) : f z ≤ M := by
  rw [hM]
  exact le_csSup ((isCompact_Icc.image_of_continuousOn hc).bddAbove) ⟨z, hz, rfl⟩

lemma nu_top {M : ℝ} (hM : M = sSup (f '' Icc a b)) :
    nu a b f (Iic M) = ENNReal.ofReal (b - a) := by
  rw [nu_apply hab hc, inter_eq_right.2, Real.volume_Ioc]
  intro z hz
  exact upper hab hc hM (Ioc_subset_Icc_self hz)

lemma nu_bot {m : ℝ} (hm : m = sInf (f '' Icc a b)) {y : ℝ} (hy : y < m) :
    nu a b f (Iic y) = 0 := by
  rw [nu_apply hab hc]
  have : f ⁻¹' Iic y ∩ Ioc a b = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have := lower hab hc hm (Ioc_subset_Icc_self h2)
    linarith
  rw [this]; simp

lemma G_key {m M : ℝ} (hm : m = sInf (f '' Icc a b)) (hM : M = sSup (f '' Icc a b))
    {x : ℝ} (hx : a < x) (hxb : x ≤ b) (y : ℝ) :
    G a b m f x ≤ y ↔ ENNReal.ofReal (x - a) ≤ nu a b f (Iic y) := by
  have hne : {y | m ≤ y ∧ ENNReal.ofReal (x - a) ≤ nu a b f (Iic y)}.Nonempty := by
    refine ⟨M, ?_, ?_⟩
    · obtain ⟨z, hz⟩ : (Icc a b).Nonempty := ⟨a, le_refl a, hab.le⟩
      exact (lower hab hc hm hz).trans (upper hab hc hM hz)
    · rw [nu_top hab hc hM]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hbdd : BddBelow {y | m ≤ y ∧ ENNReal.ofReal (x - a) ≤ nu a b f (Iic y)} :=
    ⟨m, fun _ h => h.1⟩
  constructor
  · intro h
    refine rc y _ (fun ε hε => ?_)
    obtain ⟨y', hy', hlt⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt h (by linarith : y < y + ε))
    exact hy'.2.trans (measure_mono (Iic_subset_Iic.2 hlt.le))
  · intro h
    have hmy : m ≤ y := by
      by_contra hlt
      push_neg at hlt
      rw [nu_bot hab hc hm hlt] at h
      have : x ≤ a := by simpa using h
      linarith
    exact csInf_le hbdd ⟨hmy, h⟩

lemma G_mono {m M : ℝ} (hm : m = sInf (f '' Icc a b)) (hM : M = sSup (f '' Icc a b))
    {u u' : ℝ} (huu : u ≤ u') (hu' : u' ≤ b) : G a b m f u ≤ G a b m f u' := by
  unfold G
  have hne : {y | m ≤ y ∧ ENNReal.ofReal (u' - a) ≤ nu a b f (Iic y)}.Nonempty := by
    refine ⟨M, ?_, ?_⟩
    · obtain ⟨z, hz⟩ : (Icc a b).Nonempty := ⟨a, le_refl a, hab.le⟩
      exact (lower hab hc hm hz).trans (upper hab hc hM hz)
    · rw [nu_top hab hc hM]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  refine le_csInf hne fun y hy => ?_
  exact csInf_le ⟨m, fun _ h => h.1⟩ ⟨hy.1, (ENNReal.ofReal_le_ofReal (by linarith)).trans hy.2⟩

lemma g_mono {m M : ℝ} (hm : m = sInf (f '' Icc a b)) (hM : M = sSup (f '' Icc a b)) :
    Monotone (fun x => G a b m f (min x b)) := by
  intro x x' hxx
  exact G_mono hab hc hm hM (min_le_min hxx le_rfl) (min_le_right _ _)

lemma dist_eq {m M : ℝ} (hm : m = sInf (f '' Icc a b)) (hM : M = sSup (f '' Icc a b)) :
    (volume.restrict (Ioc a b)).map (fun x => G a b m f (min x b)) = nu a b f := by
  have hg : Measurable (fun x => G a b m f (min x b)) := (g_mono hab hc hm hM).measurable
  refine Measure.ext_of_Iic _ _ (fun y => ?_)
  rw [Measure.map_apply hg measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioc]
  have hfin : nu a b f (Iic y) ≠ ⊤ := measure_ne_top _ _
  set c := (nu a b f (Iic y)).toReal with hcdef
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hcy : nu a b f (Iic y) = ENNReal.ofReal c := (ENNReal.ofReal_toReal hfin).symm
  have hcb : c ≤ b - a := by
    have := nu_le hab hc y
    rw [hcy] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 this
  have hset : (fun x => G a b m f (min x b)) ⁻¹' Iic y ∩ Ioc a b = Ioc a (a + c) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [min_eq_left h3, G_key hab hc hm hM h2 h3, hcy] at h1
      exact ⟨h2, by linarith [(ENNReal.ofReal_le_ofReal_iff hc0).1 h1]⟩
    · rintro ⟨h2, h3⟩
      have h3' : x ≤ b := by linarith
      refine ⟨?_, h2, h3'⟩
      rw [min_eq_left h3', G_key hab hc hm hM h2 h3', hcy]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [hset, Real.volume_Ioc, hcy]
  congr 1
  ring

lemma g_a {m : ℝ} (hm : m = sInf (f '' Icc a b)) : G a b m f (min a b) = m := by
  rw [min_eq_left hab.le]
  unfold G
  have : {y | m ≤ y ∧ ENNReal.ofReal (a - a) ≤ nu a b f (Iic y)} = Ici m := by
    ext y; simp
  rw [this, csInf_Ici]

lemma g_b {m M : ℝ} (hm : m = sInf (f '' Icc a b)) (hM : M = sSup (f '' Icc a b)) :
    G a b m f (min b b) = M := by
  rw [min_self]
  unfold G
  have hne : (Icc a b).Nonempty := ⟨a, le_refl a, hab.le⟩
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := hne
      exact (lower hab hc hm hz).trans (upper hab hc hM hz)
    · rw [nu_top hab hc hM]
  · rintro y ⟨hmy, hy⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨x0, hx0, hfx0⟩ := (isCompact_Icc.image_of_continuousOn hc).sSup_mem (hne.image f)
    rw [← hM] at hfx0
    have hev : ∀ᶠ z in nhdsWithin x0 (Icc a b), y < f z :=
      (hc x0 hx0).eventually (lt_mem_nhds (hfx0 ▸ hlt))
    rw [eventually_nhdsWithin_iff] at hev
    have hcl : x0 ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hx0
    obtain ⟨x1, hx1t, hx1⟩ := mem_closure_iff_nhds.1 hcl _ hev
    have hy1 : y < f x1 := hx1t (Ioo_subset_Icc_self hx1)
    have hca : ContinuousAt f x1 := hc.continuousAt (Icc_mem_nhds hx1.1 hx1.2)
    have hev2 := hca.eventually (lt_mem_nhds hy1)
    obtain ⟨V, hVsub, hVo, hx1V⟩ := mem_nhds_iff.1 hev2
    have hWo : IsOpen (V ∩ Ioo a b) := hVo.inter isOpen_Ioo
    have hWpos : 0 < volume (V ∩ Ioo a b) := hWo.measure_pos volume ⟨x1, hx1V, hx1⟩
    have hdis : Disjoint (f ⁻¹' Iic y ∩ Ioc a b) (V ∩ Ioo a b) := by
      refine Set.disjoint_left.2 (fun z hzA hzW => ?_)
      have h1 : y < f z := hVsub hzW.1
      have h2 : f z ≤ y := hzA.1
      linarith
    have hsub : (f ⁻¹' Iic y ∩ Ioc a b) ∪ (V ∩ Ioo a b) ⊆ Ioc a b :=
      union_subset inter_subset_right (fun z hz => Ioo_subset_Ioc_self hz.2)
    have h1 := measure_mono (μ := volume) hsub
    rw [measure_union hdis hWo.measurableSet, Real.volume_Ioc] at h1
    rw [nu_apply hab hc] at hy
    have h2 : ENNReal.ofReal (b - a) + volume (V ∩ Ioo a b) ≤ ENNReal.ofReal (b - a) + 0 :=
      calc _ ≤ volume (f ⁻¹' Iic y ∩ Ioc a b) + volume (V ∩ Ioo a b) := by gcongr
        _ ≤ _ := h1
        _ = _ := by simp
    have h3 := ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top h2
    exact absurd hWpos (not_lt.2 (by simpa using h3))

end main

end Son91

theorem OMA.solution : type_of% @OMA.S_mo_91829.main := by
  intro a b hab f hc _
  have hm : sInf (f '' Set.Icc a b) = sInf (f '' Set.Icc a b) := rfl
  have hM : sSup (f '' Set.Icc a b) = sSup (f '' Set.Icc a b) := rfl
  have hmono := Son91.g_mono hab hc hm hM
  refine ⟨fun x => Son91.G a b (sInf (f '' Set.Icc a b)) f (min x b),
    hmono.monotoneOn _, Son91.g_a hab hc hm, Son91.g_b hab hc hm hM, ?_⟩
  intro s t
  have hg : Measurable (fun x => Son91.G a b (sInf (f '' Set.Icc a b)) f (min x b)) :=
    hmono.measurable
  have hφ : Measurable ((Set.Icc s t).indicator (id : ℝ → ℝ)) :=
    measurable_id.indicator measurableSet_Icc
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have e1 : ∀ (h : ℝ → ℝ), ∀ x, {x | s ≤ h x ∧ h x ≤ t}.indicator h x
      = (Set.Icc s t).indicator (id : ℝ → ℝ) (h x) := by
    intro h x
    simp only [Set.indicator, Set.mem_setOf_eq, Set.mem_Icc, id]
  simp only [e1]
  have hfa := Son91.aem hab hc
  rw [← MeasureTheory.integral_map hg.aemeasurable hφ.aestronglyMeasurable,
    ← MeasureTheory.integral_map hfa hφ.aestronglyMeasurable,
    Son91.dist_eq hab hc hm hM]
  rfl
