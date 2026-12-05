import OMAStatements.S_mo_371955
import Mathlib

open MeasureTheory Set

open OMA.S_mo_371955 in
theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  intro f
  have h1 : ∀ t ≥ (1:ℝ), (∫ s in (0:ℝ)..t, f s) = 1 := by
    intro t ht
    rw [intervalIntegral.integral_of_le (by linarith)]
    show ∫ s in Ioc (0:ℝ) t, (Iic (1:ℝ)).indicator (fun _ => (1:ℝ)) s = 1
    rw [setIntegral_indicator measurableSet_Iic]
    have : Ioc (0:ℝ) t ∩ Iic 1 = Ioc 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h2⟩
    rw [this]
    simp
  refine ⟨h1, ?_, ?_⟩
  · have : ∫ t in (0:ℝ)..1, t * (f t)^2 = ∫ t in (0:ℝ)..1, t := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      have : f x = 1 := by
        show (Iic (1:ℝ)).indicator (fun _ => (1:ℝ)) x = 1
        rw [indicator_of_mem (by exact hx.2)]
      simp [this]
    rw [this]
    simp
  · intro hint
    apply not_integrableOn_Ioi_inv (a := 1)
    refine hint.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht1 : (1:ℝ) < t := ht
    simp only
    rw [h1 t ht1.le]
    field_simp
