import OMAStatements.S_arxiv_2609_00777

namespace Fab4AX
open OMA.S_arxiv_2609_00777

theorem comap_eq {A B C : Type*} [MeasurableSpace B] [MeasurableSpace C] (X : A → B)
    (F : A → C) (g : B → C) (k : C → B) (hg : Measurable g) (hk : Measurable k)
    (h1 : F = g ∘ X) (h2 : X = k ∘ F) :
    MeasurableSpace.comap F inferInstance = MeasurableSpace.comap X inferInstance := by
  apply le_antisymm
  · rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  · conv_lhs => rw [h2]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hk.comap_le

theorem meas_num (f : ℝ → ℝ) (hf : Measurable f) : Measurable (numericMap f) :=
  (measurable_inl.comp hf).sumElim measurable_inr

theorem part1 {Ω ι J₂ J₃ : Type*} (X : Ω → ι → Cell) (p₂ : J₂ → ι) (p₃ : J₃ → ι) :
    MeasurableSpace.comap (fun ω => (X ω, (fun j => numericMap H₂ (X ω (p₂ j))),
        (fun j => numericMap H₃ (X ω (p₃ j))))) inferInstance =
      MeasurableSpace.comap X inferInstance := by
  have m2 : Measurable H₂ := by unfold H₂; fun_prop
  have m3 : Measurable H₃ := by unfold H₃; fun_prop
  refine comap_eq X _
    (fun x => (x, (fun j => numericMap H₂ (x (p₂ j))), (fun j => numericMap H₃ (x (p₃ j)))))
    Prod.fst ?_ measurable_fst rfl rfl
  refine measurable_id.prodMk (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_lambda _ fun j => (meas_num H₂ m2).comp (measurable_pi_apply _)
  · exact measurable_pi_lambda _ fun j => (meas_num H₃ m3).comp (measurable_pi_apply _)

theorem imp_gen {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f g : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ x, f x = g x + a * x + b) (hb : b = 0 ∨ (observed T c).Nonempty) (ω : Ω) :
    impute T (fun ω => numericMap f (c ω)) ω =
      impute T (fun ω => numericMap g (c ω)) ω + a * impute T c ω + b := by
  have ho : ∀ h : ℝ → ℝ, observed T (fun ω => numericMap h (c ω)) = observed T c := by
    intro h
    unfold observed
    apply Finset.filter_congr
    intro s _
    cases h' : c s <;> simp [numericMap, h']
  have hs : ∑ s ∈ observed T c, (numericMap f (c s)).elim id (fun _ => 0) =
      ∑ s ∈ observed T c, (numericMap g (c s)).elim id (fun _ => 0) +
        a * ∑ s ∈ observed T c, (c s).elim id (fun _ => 0) + (observed T c).card * b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    cases h : c s with
    | inl x => simp [numericMap, hf]
    | inr u => simp [observed, h] at hs
  have fin : ∀ A B C : ℝ, (b = 0 ∨ C ≠ 0) →
      (A + a * B + C * b) / C = A / C + a * (B / C) + b := by
    intro A B C hC
    rcases hC with hC | hC
    · rw [hC]; ring
    · rw [add_div, mul_div_cancel_left₀ b hC]; ring
  have hb' : b = 0 ∨ ((observed T c).card : ℝ) ≠ 0 := by
    rcases hb with hb | hb
    · exact Or.inl hb
    · exact Or.inr (by exact_mod_cast hb.card_pos.ne')
  simp only [impute]
  rw [ho f, ho g, hs]
  cases h : c ω with
  | inl x => simp [numericMap, hf]
  | inr u => exact fin _ _ _ hb'

theorem as_le {Ω : Type*} (A B : Set (Ω → ℝ))
    (h : ∀ a ∈ A, a ∈ OMA.S_arxiv_2609_00777.affineSpan B) :
    OMA.S_arxiv_2609_00777.affineSpan A ≤ OMA.S_arxiv_2609_00777.affineSpan B := by
  unfold OMA.S_arxiv_2609_00777.affineSpan
  apply Submodule.span_le.2
  intro a ha
  rcases ha with ha | ha
  · rw [Set.mem_singleton_iff.1 ha]
    exact Submodule.subset_span (Or.inl rfl)
  · exact h a ha

theorem one_mem {Ω : Type*} (B : Set (Ω → ℝ)) :
    (1 : Ω → ℝ) ∈ OMA.S_arxiv_2609_00777.affineSpan B :=
  Submodule.subset_span (Or.inl rfl)

theorem gen_mem {Ω : Type*} (B : Set (Ω → ℝ)) (b : Ω → ℝ) (hb : b ∈ B) :
    b ∈ OMA.S_arxiv_2609_00777.affineSpan B :=
  Submodule.subset_span (Or.inr hb)

theorem part2 {Ω ι J₂ : Type*} (T : Finset Ω) (X : Ω → ι → Cell) (p₂ : J₂ → ι)
    (hne : ∀ i, (observed T (fun ω => X ω i)).Nonempty) :
    OMA.S_arxiv_2609_00777.affineSpan (Set.range (fun i => impute T fun ω => X ω i) ∪
        Set.range (fun j => impute T fun ω => numericMap H₂ (X ω (p₂ j)))) =
      OMA.S_arxiv_2609_00777.affineSpan (Set.range (fun i => impute T fun ω => X ω i) ∪
        Set.range (fun j => impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j)))) := by
  have e : ∀ j, (impute T fun ω => numericMap H₂ (X ω (p₂ j))) =
      (impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j))) - 1 := by
    intro j
    funext ω
    have := imp_gen T (fun ω => X ω (p₂ j)) H₂ (fun x => x ^ 2) 0 (-1)
      (by intro x; unfold H₂; ring) (Or.inr (hne _)) ω
    simp only [Pi.sub_apply, Pi.one_apply]
    linarith
  apply le_antisymm
  · apply as_le
    rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact gen_mem _ _ (Or.inl ⟨i, rfl⟩)
    · change (impute T fun ω => numericMap H₂ (X ω (p₂ j))) ∈ _
      rw [e j]
      exact Submodule.sub_mem _ (gen_mem _ _ (Or.inr ⟨j, rfl⟩)) (one_mem _)
  · apply as_le
    rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact gen_mem _ _ (Or.inl ⟨i, rfl⟩)
    · change (impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j))) ∈ _
      rw [(eq_sub_iff_add_eq.mp (e j)).symm]
      exact Submodule.add_mem _ (gen_mem _ _ (Or.inr ⟨j, rfl⟩)) (one_mem _)

theorem part3 {Ω ι J₃ : Type*} (T : Finset Ω) (X : Ω → ι → Cell) (p₃ : J₃ → ι) :
    OMA.S_arxiv_2609_00777.affineSpan (Set.range (fun i => impute T fun ω => X ω i) ∪
        Set.range (fun j => impute T fun ω => numericMap H₃ (X ω (p₃ j)))) =
      OMA.S_arxiv_2609_00777.affineSpan (Set.range (fun i => impute T fun ω => X ω i) ∪
        Set.range (fun j => impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j)))) := by
  have e : ∀ j, (impute T fun ω => numericMap H₃ (X ω (p₃ j))) =
      (impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j))) -
        (2 : ℝ) • (impute T fun ω => X ω (p₃ j)) := by
    intro j
    funext ω
    have := imp_gen T (fun ω => X ω (p₃ j)) H₃ (fun x => x ^ 3) (-2) 0
      (by intro x; unfold H₃; ring) (Or.inl rfl) ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  apply le_antisymm
  · apply as_le
    rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact gen_mem _ _ (Or.inl ⟨i, rfl⟩)
    · change (impute T fun ω => numericMap H₃ (X ω (p₃ j))) ∈ _
      rw [e j]
      exact Submodule.sub_mem _ (gen_mem _ _ (Or.inr ⟨j, rfl⟩))
        (Submodule.smul_mem _ _ (gen_mem _ _ (Or.inl ⟨p₃ j, rfl⟩)))
  · apply as_le
    rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact gen_mem _ _ (Or.inl ⟨i, rfl⟩)
    · change (impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j))) ∈ _
      rw [(eq_sub_iff_add_eq.mp (e j)).symm]
      exact Submodule.add_mem _ (gen_mem _ _ (Or.inr ⟨j, rfl⟩))
        (Submodule.smul_mem _ _ (gen_mem _ _ (Or.inl ⟨p₃ j, rfl⟩)))

theorem part4 {Ω K : Type*} (C : K → Ω → ℝ) (m s : K → ℝ) (hs : ∀ j, s j ≠ 0) :
    OMA.S_arxiv_2609_00777.affineSpan (Set.range (fun j ω => (C j ω - m j) / s j)) =
      OMA.S_arxiv_2609_00777.affineSpan (Set.range C) := by
  apply le_antisymm
  · apply as_le
    rintro a ⟨j, rfl⟩
    have e : (fun ω => (C j ω - m j) / s j) = (1 / s j) • C j - (m j / s j) • (1 : Ω → ℝ) := by
      funext ω
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      ring
    change (fun ω => (C j ω - m j) / s j) ∈ _
    rw [e]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (gen_mem _ _ ⟨j, rfl⟩))
      (Submodule.smul_mem _ _ (one_mem _))
  · apply as_le
    rintro a ⟨j, rfl⟩
    have e : C j = s j • (fun ω => (C j ω - m j) / s j) + m j • (1 : Ω → ℝ) := by
      funext ω
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      rw [mul_div_cancel₀ _ (hs j)]
      ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (gen_mem _ _ ⟨j, rfl⟩))
      (Submodule.smul_mem _ _ (one_mem _))

end Fab4AX

open Fab4AX in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hne
  exact ⟨part1 X p₂ p₃, part2 T X p₂ hne, part3 T X p₃, fun C m s hs => part4 C m s hs⟩
