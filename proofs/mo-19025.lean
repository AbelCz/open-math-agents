import OMAStatements.S_mo_19025

open OMA.S_mo_19025

noncomputable def son52_A (x : ℝ) : ℝ := |x| * Real.cos (Real.pi * |x|)

lemma son52_A_cont : Continuous son52_A := by
  unfold son52_A; fun_prop

lemma son52_A_even (k : ℕ) : son52_A (2 * k) = 2 * k := by
  unfold son52_A
  have h1 : |(2 : ℝ) * k| = 2 * k := abs_of_nonneg (by positivity)
  rw [h1]
  have : Real.pi * (2 * (k : ℝ)) = (k : ℝ) * (2 * Real.pi) := by ring
  rw [this, Real.cos_nat_mul_two_pi]; ring

lemma son52_A_odd (k : ℕ) : son52_A (2 * k + 1) = -(2 * k + 1) := by
  unfold son52_A
  have h1 : |(2 : ℝ) * k + 1| = 2 * k + 1 := abs_of_nonneg (by positivity)
  rw [h1]
  have : Real.pi * (2 * (k : ℝ) + 1) = (k : ℝ) * (2 * Real.pi) + Real.pi := by ring
  rw [this, Real.cos_nat_mul_two_pi_add_pi]; ring

lemma son52_A_surj : Function.Surjective son52_A := by
  intro c
  rcases le_or_gt 0 c with hc | hc
  · obtain ⟨k, hk⟩ := exists_nat_ge c
    have h0 : son52_A 0 = 0 := by simp [son52_A]
    have := intermediate_value_Icc (show (0 : ℝ) ≤ 2 * k by positivity)
      son52_A_cont.continuousOn
    have hc' : c ∈ Set.Icc (son52_A 0) (son52_A (2 * k)) := by
      rw [h0, son52_A_even]; constructor <;> linarith
    obtain ⟨x, _, hx⟩ := this hc'
    exact ⟨x, hx⟩
  · obtain ⟨k, hk⟩ := exists_nat_ge (-c)
    have h0 : son52_A 0 = 0 := by simp [son52_A]
    have := intermediate_value_Icc' (show (0 : ℝ) ≤ 2 * k + 1 by positivity)
      son52_A_cont.continuousOn
    have hc' : c ∈ Set.Icc (son52_A (2 * k + 1)) (son52_A 0) := by
      rw [h0, son52_A_odd]; constructor <;> linarith
    obtain ⟨x, _, hx⟩ := this hc'
    exact ⟨x, hx⟩

noncomputable def son52_Bf (y : ℝ) : ℝ := y * |Real.cos (Real.pi * y)|

lemma son52_Bf_cont : Continuous son52_Bf := by
  unfold son52_Bf; fun_prop

lemma son52_Bf_even (k : ℕ) : son52_Bf (2 * k) = 2 * k := by
  unfold son52_Bf
  have : Real.pi * (2 * (k : ℝ)) = (k : ℝ) * (2 * Real.pi) := by ring
  rw [this, Real.cos_nat_mul_two_pi]; simp

lemma son52_Bf_surj (c : ℝ) (hc : 0 ≤ c) : ∃ y : ℝ, 0 ≤ y ∧ son52_Bf y = c := by
  obtain ⟨k, hk⟩ := exists_nat_ge c
  have h0 : son52_Bf 0 = 0 := by simp [son52_Bf]
  have := intermediate_value_Icc (show (0 : ℝ) ≤ 2 * k by positivity)
    son52_Bf_cont.continuousOn
  have hc' : c ∈ Set.Icc (son52_Bf 0) (son52_Bf (2 * k)) := by
    rw [h0, son52_Bf_even]; constructor <;> linarith
  obtain ⟨x, hx1, hx⟩ := this hc'
  exact ⟨x, hx1.1, hx⟩

lemma son52_not_homeo : ¬ Nonempty (ℝ ≃ₜ NNReal) := by
  rintro ⟨h⟩
  have h1 : IsPreconnected ({0}ᶜ : Set NNReal) := by
    rw [isPreconnected_iff_ordConnected]
    constructor
    intro x hx y hy z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx hy ⊢
    intro hz0
    apply hx
    rw [hz0] at hz
    exact le_antisymm (hz.1) zero_le
  have h2 : IsPreconnected ({h.symm 0}ᶜ : Set ℝ) := by
    have : ({h.symm 0}ᶜ : Set ℝ) = h ⁻¹' ({0}ᶜ) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · intro hx h0; apply hx; rw [← h0]; simp
      · intro hx h0; apply hx; rw [h0]; simp
    rw [this]
    exact h.isPreconnected_preimage.2 h1
  rw [isPreconnected_iff_ordConnected] at h2
  have := h2.out (show h.symm 0 - 1 ∈ ({h.symm 0}ᶜ : Set ℝ) by simp)
    (show h.symm 0 + 1 ∈ ({h.symm 0}ᶜ : Set ℝ) by simp)
  have hm : h.symm 0 ∈ Set.Icc (h.symm 0 - 1) (h.symm 0 + 1) := by
    constructor <;> linarith
  exact this hm rfl

noncomputable def son52_f : C(ℝ, NNReal) := ⟨fun x => ‖x‖₊, continuous_nnnorm⟩

noncomputable def son52_g : C(NNReal, ℝ) :=
  ⟨fun y => (y : ℝ) * Real.cos (Real.pi * y), by fun_prop⟩

lemma son52_gf (x : ℝ) : son52_g (son52_f x) = son52_A x := by
  simp [son52_g, son52_f, son52_A]

lemma son52_fg (y : NNReal) : ((son52_f (son52_g y) : NNReal) : ℝ) = son52_Bf y := by
  simp [son52_g, son52_f, son52_Bf, abs_mul]

theorem OMA.solution : type_of% @OMA.S_mo_19025.main := by
  have hgf : (son52_g.comp son52_f : ℝ → ℝ) = son52_A := by
    funext x; exact son52_gf x
  have hsurjA : Function.Surjective (⇑son52_g ∘ ⇑son52_f) := by
    have : (⇑son52_g ∘ ⇑son52_f) = son52_A := by funext x; exact son52_gf x
    rw [this]; exact son52_A_surj
  have hsurjB : Function.Surjective (⇑son52_f ∘ ⇑son52_g) := by
    intro y
    obtain ⟨z, hz, hzy⟩ := son52_Bf_surj (y : ℝ) y.2
    refine ⟨Real.toNNReal z, ?_⟩
    apply NNReal.eq
    show ((son52_f (son52_g (Real.toNNReal z)) : NNReal) : ℝ) = y
    rw [son52_fg, Real.coe_toNNReal z hz]; exact hzy
  refine ⟨ℝ, NNReal, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, son52_f, son52_g, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨fun p => (1 - (p.1 : ℝ)) * son52_g (son52_f p.2) + (p.1 : ℝ) * p.2, ?_⟩, ?_, ?_⟩⟩
    · have := son52_g.continuous; have := son52_f.continuous
      fun_prop
    · intro x; simp
    · intro x; simp
  · refine ⟨⟨⟨fun p => Real.toNNReal ((1 - (p.1 : ℝ)) * ((son52_f (son52_g p.2) : NNReal) : ℝ)
        + (p.1 : ℝ) * (p.2 : ℝ)), ?_⟩, ?_, ?_⟩⟩
    · have := son52_g.continuous; have := son52_f.continuous
      exact continuous_real_toNNReal.comp (by fun_prop)
    · intro x; simp
    · intro x; simp
  · rintro ⟨N, N', h1, _⟩
    have := h1 1 (by
      obtain ⟨x, hx⟩ := (hsurjA.iterate N) 1
      exact ⟨x, hx⟩)
    rw [son52_gf] at this
    simp [son52_A] at this
    norm_num at this
  · have e1 : (⋂ n : ℕ, Set.range ((⇑son52_g ∘ ⇑son52_f)^[n + 1])) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iInter.2 fun n => (hsurjA.iterate (n + 1)) x
    have e2 : (⋂ n : ℕ, Set.range ((⇑son52_f ∘ ⇑son52_g)^[n + 1])) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iInter.2 fun n => (hsurjB.iterate (n + 1)) x
    rw [e1, e2]
    rintro ⟨e⟩
    exact son52_not_homeo ⟨(Homeomorph.Set.univ ℝ).symm.trans (e.trans (Homeomorph.Set.univ NNReal))⟩
