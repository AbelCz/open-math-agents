import OMAReductions.R_oeis_a000952_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a000952_R1_H2_R1.H1 := by
  intro F _ _ _ hF d hd
  have hpt : ∀ x : F, quadraticChar F x * quadraticChar F (x + d) =
      quadraticChar F (1 + d * x⁻¹) - (if x = 0 then 1 else 0) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have h1 : x + d = x * (1 + d * x⁻¹) := by field_simp
      rw [h1, map_mul, ← mul_assoc, if_neg hx, sub_zero]
      have := quadraticChar_sq_one hx
      rw [sq] at this
      rw [this, one_mul]
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib]
  have hb : Function.Bijective (fun x : F => d * x⁻¹) :=
    (Equiv.mulLeft₀ d hd).bijective.comp inv_involutive.bijective
  have h2 : ∑ x : F, quadraticChar F (1 + d * x⁻¹) = 0 := by
    refine (Function.Bijective.sum_comp hb (fun y : F => quadraticChar F (1 + y))).trans ?_
    have h3 : ∑ y : F, quadraticChar F (1 + y) = ∑ y : F, quadraticChar F y :=
      Fintype.sum_equiv (Equiv.addLeft 1) _ _ (fun y => rfl)
    rw [h3]
    exact quadraticChar_sum_zero hF
  rw [h2]
  simp
