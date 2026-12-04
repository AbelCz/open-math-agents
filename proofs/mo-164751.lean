import OMAStatements.S_mo_164751
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_164751.main := by
  intro Y X _ _ _ _ ν _ μ _ κ _
  have hid : μ.map (fun a : Y × X => (Prod.fst a, Prod.snd a)) = μ := by
    have : (fun a : Y × X => (Prod.fst a, Prod.snd a)) = id := by
      funext a; rfl
    rw [this, Measure.map_id]
  refine ⟨Measure.fst_compProd ν κ, ?_, ?_⟩
  · intro h
    have hfst : μ.fst = ν := by rw [← h, Measure.fst_compProd]
    refine ⟨hfst, ?_⟩
    have hκ : μ.map (fun a : Y × X => (Prod.fst a, Prod.snd a)) = μ.map Prod.fst ⊗ₘ κ := by
      rw [hid]
      have : μ.map Prod.fst = ν := hfst
      rw [this, h]
    have := condDistrib_ae_eq_of_measure_eq_compProd (μ := μ) (Y := (Prod.snd : Y × X → X))
      (Prod.fst : Y × X → Y) measurable_snd.aemeasurable hκ
    have h2 : μ.map Prod.fst = ν := hfst
    rwa [h2] at this
  · rintro ⟨hfst, hae⟩
    have h2 : μ.map Prod.fst = ν := hfst
    rw [← Measure.compProd_congr hae, ← h2,
      compProd_map_condDistrib measurable_snd.aemeasurable, hid]
