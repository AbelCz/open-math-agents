import OMAStatements.S_mo_279790
open OMA.S_mo_279790
open scoped IntermediateField.algebraAdjoinAdjoin

lemma alg_field_iff {k E : Type} [Field k] [Field E] [Algebra k E] (s : Set E) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k s) E ↔
      Algebra.IsAlgebraic (Algebra.adjoin k s) E := by
  constructor
  · intro h
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin k s) (IntermediateField.adjoin k s) E
  · intro h
    exact Algebra.IsAlgebraic.extendScalars (R := Algebra.adjoin k s)
      (Subalgebra.inclusion_injective _)

theorem OMA.solution : type_of% @OMA.S_mo_279790.main := by
  intro k L _ _ _ _ K
  have part2 : Algebra.trdeg k K = 1 → ∀ t : K, Transcendental k t →
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) K := by
    intro h1 t ht
    have hind : AlgebraicIndependent k (fun _ : Unit => t) :=
      algebraicIndependent_unique_type_iff.mpr ht
    have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
      hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [h1]; simp)
    exact hb.isAlgebraic_field
  refine ⟨⟨?_, ?_⟩, part2⟩
  · intro h1
    have hne : Algebra.trdeg k K ≠ 0 := by rw [h1]; exact one_ne_zero
    obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff).1 hne
    exact ⟨t, ht, part2 h1 t ht⟩
  · rintro ⟨t, ht, halg⟩
    have hind : AlgebraicIndependent k (fun _ : Unit => t) :=
      algebraicIndependent_unique_type_iff.mpr ht
    have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
      hind.isTranscendenceBasis_iff_isAlgebraic.2 ((alg_field_iff _).1 halg)
    have := hb.cardinalMk_eq_trdeg
    simpa using this.symm
