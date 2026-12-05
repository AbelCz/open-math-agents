import OMAStatements.S_mo_277648

-- Problem: Iterated crossproducts
-- Upstream: formal-conjectures statements/mo-277648.lean:0 (declaration OMA.S_mo_277648.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix OMA.S_mo_277648

lemma crosses_smul_277648 (a : ℝ) (v : Triple) : crosses (a • v) = a ^ 2 • crosses v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crosses, cross_apply, Pi.smul_apply] <;> ring

lemma crosses_crosses_277648 (v : Triple) :
    crosses (crosses v) = (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) • v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crosses, cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply] <;> ring

lemma radius_smul_277648 (a : ℝ) (v : Triple) : radius (a • v) = |a| * radius v := by
  unfold radius
  simp only [Pi.smul_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  rw [← mul_max_of_nonneg _ _ (abs_nonneg a), ← mul_max_of_nonneg _ _ (abs_nonneg a)]

lemma radius_pos_277648 (w : Triple) (h : w ≠ 0) : 0 < radius w := by
  unfold radius
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra hc; push_neg at hc; exact h (funext hc)
  have hpos : 0 < ‖WithLp.toLp 2 (w i)‖ := by
    rw [norm_pos_iff]
    intro h0
    exact hi (by simpa using h0)
  fin_cases i
  · exact lt_of_lt_of_le hpos (le_max_left _ _)
  · exact lt_of_lt_of_le hpos ((le_max_left _ _).trans (le_max_right _ _))
  · exact lt_of_lt_of_le hpos ((le_max_right _ _).trans (le_max_right _ _))

lemma part3_277648 (v : Triple) (hD : v 0 ⬝ᵥ (v 1 ⨯₃ v 2) ≠ 0) :
    step (step (step v)) = step v := by
  have hv0 : v ≠ 0 := by
    rintro rfl; apply hD; simp
  have hDc : crosses (crosses v) = (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) • v := crosses_crosses_277648 v
  have hz : crosses (0 : Triple) = 0 := by
    ext i j; fin_cases i <;> simp [crosses]
  have hc0 : crosses v ≠ 0 := by
    intro h0
    rw [h0, hz] at hDc
    exact hv0 ((smul_eq_zero.1 hDc.symm).resolve_left hD)
  have hr : 0 < radius (crosses v) := radius_pos_277648 _ hc0
  have hρ : 0 < radius v := radius_pos_277648 _ hv0
  have s1 : step v = (radius (crosses v))⁻¹ • crosses v := rfl
  have s2 : ∃ t : ℝ, t ≠ 0 ∧ step (step v) = t • v := by
    refine ⟨(|(radius (crosses v))⁻¹ ^ 2 * (v 0 ⬝ᵥ (v 1 ⨯₃ v 2))| * radius v)⁻¹ *
      ((radius (crosses v))⁻¹ ^ 2 * (v 0 ⬝ᵥ (v 1 ⨯₃ v 2))), ?_, ?_⟩
    · have h1 : (radius (crosses v))⁻¹ ^ 2 * (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) ≠ 0 :=
        mul_ne_zero (by positivity) hD
      exact mul_ne_zero (inv_ne_zero (mul_ne_zero (abs_ne_zero.2 h1) hρ.ne')) h1
    · show OMA.S_mo_277648.normalize (crosses (step v)) = _
      rw [s1, crosses_smul_277648, hDc, smul_smul]
      unfold OMA.S_mo_277648.normalize
      rw [radius_smul_277648, smul_smul]
  obtain ⟨t, ht, e2⟩ := s2
  show OMA.S_mo_277648.normalize (crosses (step (step v))) = step v
  rw [e2, crosses_smul_277648]
  unfold OMA.S_mo_277648.normalize
  rw [radius_smul_277648, smul_smul, s1]
  congr 1
  rw [abs_of_nonneg (sq_nonneg t)]
  have : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  field_simp

lemma hA_277648 (v : Triple) (i j : Fin 3) : v i ⨯₃ v j ∈ signed (crosses v) := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact Or.inl (cross_self _)
  · exact Or.inr ⟨2, Or.inl rfl⟩
  · exact Or.inr ⟨1, Or.inr (by rw [← cross_anticomm]; rfl)⟩
  · exact Or.inr ⟨2, Or.inr (by rw [← cross_anticomm]; rfl)⟩
  · exact Or.inl (cross_self _)
  · exact Or.inr ⟨0, Or.inl rfl⟩
  · exact Or.inr ⟨1, Or.inl rfl⟩
  · exact Or.inr ⟨0, Or.inr (by rw [← cross_anticomm]; rfl)⟩
  · exact Or.inl (cross_self _)

lemma hneg_277648 (w : Triple) (x : Vec) (hx : x ∈ signed w) : -x ∈ signed w := by
  rcases hx with rfl | ⟨k, rfl | rfl⟩
  · exact Or.inl (neg_zero)
  · exact Or.inr ⟨k, Or.inr rfl⟩
  · exact Or.inr ⟨k, Or.inl (neg_neg _)⟩

lemma hAeq_277648 (v : Triple) :
    {z | ∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z} = signed (crosses v) := by
  ext z
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    exact hA_277648 v i j
  · intro hz
    rcases hz with rfl | ⟨k, rfl | rfl⟩
    · exact ⟨v 0, ⟨0, rfl⟩, v 0, ⟨0, rfl⟩, cross_self _⟩
    · fin_cases k
      · exact ⟨v 1, ⟨1, rfl⟩, v 2, ⟨2, rfl⟩, rfl⟩
      · exact ⟨v 2, ⟨2, rfl⟩, v 0, ⟨0, rfl⟩, rfl⟩
      · exact ⟨v 0, ⟨0, rfl⟩, v 1, ⟨1, rfl⟩, rfl⟩
    · fin_cases k
      · exact ⟨v 2, ⟨2, rfl⟩, v 1, ⟨1, rfl⟩, by rw [← cross_anticomm]; rfl⟩
      · exact ⟨v 0, ⟨0, rfl⟩, v 2, ⟨2, rfl⟩, by rw [← cross_anticomm]; rfl⟩
      · exact ⟨v 1, ⟨1, rfl⟩, v 0, ⟨0, rfl⟩, by rw [← cross_anticomm]; rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_277648.main := by
  refine ⟨fun v => ⟨hAeq_277648 v, ?_⟩, fun v hD => part3_277648 v hD⟩
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | ⟨i, rfl | rfl⟩ <;> rcases hb with rfl | ⟨j, rfl | rfl⟩ <;>
      (try simp only [map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply, neg_neg, neg_zero])
    all_goals first
      | exact Or.inl rfl
      | exact hA_277648 v _ _
      | exact hneg_277648 _ _ (hA_277648 v _ _)
  · intro hz
    rw [← hAeq_277648 v] at hz
    obtain ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩ := hz
    exact ⟨v i, Or.inr ⟨i, Or.inl rfl⟩, v j, Or.inr ⟨j, Or.inl rfl⟩, rfl⟩
