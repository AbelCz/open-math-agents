import OMAStatements.S_mo_210042
import Mathlib

open Polynomial Set

theorem OMA.solution : type_of% @OMA.S_mo_210042.main := by
  intro k _ t locus
  have hloc : locus = {p | t ∈ p.asIdeal} := by
    ext p
    simp only [locus, Set.mem_setOf_eq]
    set c : p.asIdeal.ResidueField := algebraMap k[X] p.asIdeal.ResidueField t with hc
    rw [show (t ∈ p.asIdeal) ↔ c = 0 from (Ideal.algebraMap_residueField_eq_zero).symm]
    constructor
    · intro hsurj
      by_contra hne
      obtain ⟨f, hf⟩ := hsurj 1
      have hne' : (C c * X - 1 : p.asIdeal.ResidueField[X]) ≠ 0 := by
        intro h0
        have := congrArg (fun q => q.coeff 1) h0
        simp [coeff_C_mul, coeff_X, coeff_one] at this
        exact hne this
      have hdeg : (C c * X - 1 : p.asIdeal.ResidueField[X]).natDegree = 1 := by
        rw [sub_eq_add_neg]
        have : (C c * X : p.asIdeal.ResidueField[X]).natDegree = 1 := by
          rw [natDegree_C_mul_X _ hne]
        rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [this]
      have hf0 : f ≠ 0 := by
        rintro rfl
        simp at hf
      have := congrArg natDegree hf
      rw [natDegree_mul hne' hf0, hdeg] at this
      simp at this
    · intro h0 y
      refine ⟨-y, ?_⟩
      simp [h0]
  let p0 : PrimeSpectrum k[X] :=
    ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).2 prime_X⟩
  have hp0 : p0 ∈ locus := by
    rw [hloc]
    exact Ideal.mem_span_singleton_self X
  refine ⟨hloc, ⟨p0, hp0⟩, ?_⟩
  intro hopen
  obtain ⟨_, ⟨f, rfl⟩, hpf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hopen p0 hp0
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen _ _).1 hpf (Ideal.zero_mem _)
  let g : PrimeSpectrum k[X] := ⟨⊥, Ideal.bot_prime⟩
  have hg : g ∈ PrimeSpectrum.basicOpen f := by
    rw [PrimeSpectrum.mem_basicOpen]
    simpa [g] using hf0
  have := hsub hg
  rw [hloc] at this
  change X ∈ (⊥ : Ideal k[X]) at this
  rw [Ideal.mem_bot] at this
  exact X_ne_zero this
