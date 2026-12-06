import OMAStatements.S_mo_390035
import Mathlib

open Topology MeasureTheory

theorem son18_main {H K G : Type*} [Group H] [Group K] [Group G]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace G]
    [IsTopologicalGroup H] [IsTopologicalGroup K] [IsTopologicalGroup G]
    [SecondCountableTopology H] [SecondCountableTopology K] [LocallyCompactSpace K]
    [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace G]
    [BorelSpace H] [BorelSpace K] [BorelSpace G]
    (ν : Measure H) (η : Measure K) [ν.IsHaarMeasure] [η.IsHaarMeasure]
    [SFinite ν] [SFinite η]
    (i : H →* G) (j : K →* G) (e : H × K ≃ₜ G) (φ : K → H → H)
    (he : ∀ h k, e (h, k) = i h * j k)
    (hφm : ∀ k, Measurable (φ k))
    (hφ : ∀ k h, j k * i h = i (φ k h) * j k) :
    ((Measure.map e (ν.prod η)).IsHaarMeasure ↔ ∀ k, MeasurePreserving (φ k) ν ν) := by
  have hmul : ∀ k' h k, j k' * e (h, k) = e (φ k' h, k' * k) := by
    intro k' h k
    rw [he, he, ← mul_assoc, hφ, mul_assoc, ← map_mul]
  have hem : Measurable e := e.continuous.measurable
  have hmul2 : ∀ h0 k0 h k, e (h0, k0) * e (h, k) = e (h0 * φ k0 h, k0 * k) := by
    intro h0 k0 h k
    simp only [he, map_mul]
    calc i h0 * j k0 * (i h * j k) = i h0 * (j k0 * i h) * j k := by simp only [mul_assoc]
      _ = _ := by rw [hφ]; simp only [mul_assoc]
  constructor
  · intro hH k'
    refine ⟨hφm k', ?_⟩
    ext A hA
    rw [Measure.map_apply (hφm k') hA]
    obtain ⟨C, hCc, hCn⟩ := exists_compact_mem_nhds (1 : K)
    have hBm : MeasurableSet (interior C) := isOpen_interior.measurableSet
    have hBpos : 0 < η (interior C) :=
      isOpen_interior.measure_pos η ⟨1, mem_interior_iff_mem_nhds.mpr hCn⟩
    have hBfin : η (interior C) < ⊤ :=
      lt_of_le_of_lt (measure_mono interior_subset) hCc.measure_lt_top
    set B := interior C with hBdef
    have hemb : MeasurableEmbedding e := e.measurableEmbedding
    have key := (Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := Measure.map e (ν.prod η)) (j k'))
    have h1 : Measure.map (fun g => j k' * g) (Measure.map e (ν.prod η)) (e '' (A ×ˢ B)) =
        Measure.map e (ν.prod η) (e '' (A ×ˢ B)) := by rw [key]
    rw [Measure.map_apply (measurable_const_mul _) (hemb.measurableSet_image.mpr (hA.prod hBm)),
      hemb.map_apply, hemb.map_apply] at h1
    have hpre : (fun g => j k' * g) ⁻¹' (e '' (A ×ˢ B)) = e '' ((φ k' ⁻¹' A) ×ˢ ((fun k => k' * k) ⁻¹' B)) := by
      ext g
      obtain ⟨⟨h, k⟩, rfl⟩ := e.surjective g
      simp only [Set.mem_preimage, hmul, Set.mem_image, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨a, b, hab, hab2⟩
        have := e.injective hab2
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨h, k, hab, rfl⟩
      · rintro ⟨a, b, hab, hab2⟩
        have := e.injective hab2
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨_, _, hab, rfl⟩
    rw [hpre] at h1
    simp only [hemb.injective.preimage_image] at h1
    rw [Measure.prod_prod, Measure.prod_prod, measure_preimage_mul η k' B] at h1
    exact (ENNReal.mul_left_inj hBpos.ne' hBfin.ne).mp h1
  · intro hφp
    have hν : ∀ (h0 : H), MeasurePreserving (fun h => h0 * h) ν ν := fun h0 => measurePreserving_mul_left ν h0
    have hη : ∀ (k0 : K), MeasurePreserving (fun k => k0 * k) η η := fun k0 => measurePreserving_mul_left η k0
    have hfin : IsFiniteMeasureOnCompacts (Measure.map e (ν.prod η)) := by
      refine ⟨fun C hC => ?_⟩
      have hC' : IsCompact (e ⁻¹' C) := e.isCompact_preimage.mpr hC
      have h1 : IsCompact (Prod.fst '' (e ⁻¹' C)) := hC'.image continuous_fst
      have h2 : IsCompact (Prod.snd '' (e ⁻¹' C)) := hC'.image continuous_snd
      have hsub : e ⁻¹' C ⊆ (Prod.fst '' (e ⁻¹' C)) ×ˢ (Prod.snd '' (e ⁻¹' C)) := by
        intro p hp
        exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
      rw [e.measurableEmbedding.map_apply]
      refine lt_of_le_of_lt (measure_mono hsub) ?_
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top h1.measure_lt_top h2.measure_lt_top
    have hopen : (Measure.map e (ν.prod η)).IsOpenPosMeasure := by
      refine ⟨fun U hU hne => ?_⟩
      have hU' : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
      obtain ⟨p, hp⟩ := hne
      have hp' : e.symm p ∈ e ⁻¹' U := by simpa using hp
      obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := isOpen_prod_iff.mp hU' (e.symm p).1 (e.symm p).2 (by simpa using hp')
      rw [e.measurableEmbedding.map_apply]
      refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hAB))
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hA.measure_pos ν ⟨_, hpA⟩).ne' (hB.measure_pos η ⟨_, hpB⟩).ne'
    have hinv : (Measure.map e (ν.prod η)).IsMulLeftInvariant := by
      refine ⟨fun g => ?_⟩
      obtain ⟨⟨h0, k0⟩, rfl⟩ := e.surjective g
      have hΦ : MeasurePreserving (Prod.map (φ k0) id) (ν.prod η) (ν.prod η) :=
        (hφp k0).prod (MeasurePreserving.id η)
      have hT : MeasurePreserving (Prod.map (fun h => h0 * h) (fun k => k0 * k)) (ν.prod η) (ν.prod η) :=
        (hν h0).prod (hη k0)
      have hS := hT.comp hΦ
      have hfun : (fun x => e (h0, k0) * x) ∘ e = e ∘ (Prod.map (fun h => h0 * h) (fun k => k0 * k) ∘ Prod.map (φ k0) id) := by
        funext ⟨h, k⟩
        simp only [Function.comp, Prod.map]
        exact hmul2 h0 k0 h k
      rw [Measure.map_map (measurable_const_mul _) hem, hfun, ← Measure.map_map hem hS.measurable, hS.map_eq]
    exact ⟨⟩

theorem OMA.solution : type_of% @OMA.S_mo_390035.main := @son18_main
