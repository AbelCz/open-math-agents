import OMAStatements.S_mo_371955

open Set MeasureTheory

lemma int_f (t : ℝ) (ht : 1 ≤ t) :
    (∫ s in (0:ℝ)..t, Set.indicator (Iic (1:ℝ)) (fun _ => (1:ℝ)) s) = 1 := by
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Iic]
  have : Ioc (0:ℝ) t ∩ Iic 1 = Ioc 0 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans ht⟩, h2⟩
  rw [this]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  intro f
  refine ⟨fun t ht => int_f t ht, ?_, ?_⟩
  · have : ∀ t ∈ uIcc (0:ℝ) 1, t * (f t) ^ 2 = t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have : f t = 1 := by simp [f, ht.2]
      rw [this]; ring
    rw [intervalIntegral.integral_congr this, integral_id]
    norm_num
  · intro h
    have heq : EqOn (fun t : ℝ => t * ((∫ s in (0:ℝ)..t, f s) / t) ^ 2) (fun t => t⁻¹) (Ioi 1) := by
      intro t ht
      have ht' : (1:ℝ) < t := ht
      simp only
      rw [show (∫ s in (0:ℝ)..t, f s) = 1 from int_f t ht'.le]
      field_simp
    rw [integrableOn_congr_fun heq measurableSet_Ioi] at h
    exact not_integrableOn_Ioi_inv h
