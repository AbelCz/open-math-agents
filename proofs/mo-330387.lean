import OMAStatements.S_mo_330387
import Mathlib

open MeasureTheory Set

open OMA.S_mo_330387 in
theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
  set g : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s with hg
  have hle : ∀ t : ℝ, t ≤ 1 → g t = t := by
    intro t ht
    have : g t = ∫ s in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs1 : s ≤ 1 := by
        rcases Set.mem_uIcc.mp hs with h | h <;> linarith [h.1, h.2]
      show (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s = 1
      rw [indicator_of_mem (mem_Iic.mpr hs1)]
    rw [this]
    simp
  have hge : ∀ t : ℝ, 1 ≤ t → g t = 1 := by
    intro t ht
    show ∫ s in (0:ℝ)..t, (Iic (1:ℝ)).indicator (fun _ => (1:ℝ)) s = 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [setIntegral_indicator measurableSet_Iic]
    have : Ioc (0:ℝ) t ∩ Iic 1 = Ioc 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h2⟩
    rw [this]
    simp
  refine ⟨fun t ht => hle t ht.2, fun t ht => hge t ht, ?_⟩
  intro hd
  have h := hd.hasDerivAt
  have hL : HasDerivWithinAt g 1 (Iic 1) 1 :=
    (hasDerivWithinAt_id (1 : ℝ) (Iic 1)).congr (fun t ht => hle t ht) (hle 1 le_rfl)
  have hR : HasDerivWithinAt g 0 (Ici 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr (fun t ht => hge t ht) (hge 1 le_rfl)
  have e1 : deriv g 1 = 1 :=
    (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ (h.hasDerivWithinAt) hL
  have e2 : deriv g 1 = 0 :=
    (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ (h.hasDerivWithinAt) hR
  rw [e1] at e2
  exact one_ne_zero e2
