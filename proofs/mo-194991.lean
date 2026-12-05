import OMAStatements.S_mo_194991
import Mathlib

open MeasureTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_194991.main := by
  refine ⟨?_, ?_⟩
  · intro Ω m d 𝓕 f hcont
    constructor
    · intro h X hX i
      letI mp : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (𝓕 i)
      have hu := measurable_uncurry_of_continuous_of_measurable (ι := Fin d → ℝ)
        (α := Set.Iic i × Ω) (β := ℝ) (m := mp) (u := fun x p => f x p.1 p.2)
        (fun p => hcont p.1 p.2) (fun x => h x i)
      have hXm : Measurable fun p : Set.Iic i × Ω => X p.1 p.2 := hX i
      exact hu.comp (hXm.prodMk measurable_id)
    · intro h x
      exact h (fun _ _ => x) (isProgressive_const 𝓕 x)
  · refine ⟨⟨fun _ => ⊥, fun _ _ _ => le_rfl, fun _ => bot_le⟩,
      fun x _ ω => x 0 * (if ω then 1 else 0), fun _ _ => fun _ => 1, ?_, ?_, ?_⟩
    · intro t ω
      exact (continuous_apply 0).mul continuous_const
    · exact isProgressive_const _ _
    · intro h
      have h0 := h 0
      have hg : @Measurable Bool (Set.Iic (0 : ℝ≥0) × Bool) ⊥
          (Subtype.instMeasurableSpace.prod ⊥) (fun ω => ((⟨0, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic (0 : ℝ≥0)), ω)) :=
        by
          refine Measurable.prodMk ?_ ?_
          · exact measurable_const
          · exact measurable_id
      have hm := @Measurable.comp Bool (Set.Iic (0 : ℝ≥0) × Bool) ℝ ⊥
        (Subtype.instMeasurableSpace.prod ⊥) _ _ _ h0 hg
      have hs := hm (measurableSet_singleton (1 : ℝ))
      have hs2 : MeasurableSet[⊥] ({true} : Set Bool) := by
        convert hs using 1
        ext ω; cases ω <;> simp
      have hs := hs2
      rcases (MeasurableSpace.measurableSet_bot_iff.mp hs) with h1 | h1
      · have := congrArg (fun s => true ∈ s) h1
        simp at this
      · have := congrArg (fun s => false ∈ s) h1
        simp at this
