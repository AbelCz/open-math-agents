import OMAStatements.S_arxiv_1910_03305

theorem OMA.aux (m k : ℕ) (N : Matrix (Fin m) (Fin k) ℂ) :
    (∃ β : Fin k → ℂ, β ≠ 0 ∧ N.mulVec β = 0) ↔
      ∀ rows : Fin k ↪ Fin m, (N.submatrix rows id).det = 0 := by
  constructor
  · rintro ⟨β, hβ, h⟩ rows
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨β, hβ, ?_⟩
    ext i
    simpa [Matrix.mulVec, dotProduct] using congrFun h (rows i)
  · intro h
    by_contra hcon
    push_neg at hcon
    have hinj : Function.Injective N.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro β hβ
      by_contra hne
      exact hcon β hne (by simpa using hβ)
    have hrank : N.rank = k := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj]; simp
    rw [Matrix.rank_eq_finrank_span_row] at hrank
    obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range N.row)
    have hli' : LinearIndependent ℂ (f ∘ Fin.cast hrank.symm) :=
      hli.comp _ (Fin.cast_injective _)
    choose r hr using fun i : Fin k => hf (Fin.cast hrank.symm i)
    have hrinj : Function.Injective r := by
      intro i j hij
      apply hli'.injective
      show f (Fin.cast hrank.symm i) = f (Fin.cast hrank.symm j)
      rw [← hr i, ← hr j, hij]
    have hsub : N.submatrix r id = Matrix.of (f ∘ Fin.cast hrank.symm) := by
      ext i j
      have := congrFun (hr i) j
      simpa [Matrix.row, Function.comp] using this
    have hdet := h ⟨r, hrinj⟩
    change (N.submatrix r id).det = 0 at hdet
    rw [hsub] at hdet
    have hu : IsUnit (Matrix.of (f ∘ Fin.cast hrank.symm)) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp hli'
    rw [Matrix.isUnit_iff_isUnit_det, hdet] at hu
    exact not_isUnit_zero hu

open MvPolynomial OMA.S_arxiv_1910_03305 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03305.main := by
  intro m n k a
  have hF : fittingConfigurations (m := m) a = zeroLocus ℂ (minorIdeal (m := m) a) := by
    ext x
    rw [minorIdeal, zeroLocus_span]
    simp only [fittingConfigurations, Set.mem_setOf_eq, Set.forall_mem_range]
    rw [OMA.aux]
    apply forall_congr'
    intro rows
    rw [AlgHom.map_det]
    rfl
  rw [hF]
  apply le_antisymm
  · exact zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus _)
  · exact zeroLocus_vanishingIdeal_le _
