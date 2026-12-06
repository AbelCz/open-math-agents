import OMAStatements.S_arxiv_2505_18108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_18108.main := by
  intro R _ l N u x y d w c
  have h : OMA.S_arxiv_2505_18108.adoIdeal (N := N) (OMA.S_arxiv_2505_18108.adoRelations u x y w c) d
      (fun m => Polynomial.X ^ (2 * m) - 1) ≤
      OMA.S_arxiv_2505_18108.adoIdeal (N := N) (OMA.S_arxiv_2505_18108.adoRelations u x y w c) d
      (fun m => Polynomial.cyclotomic (2 * m) ℤ) := by
    unfold OMA.S_arxiv_2505_18108.adoIdeal
    refine iInf_mono fun m => sup_le_sup_left ?_ _
    rw [Ideal.span_singleton_le_span_singleton]
    have h1 : Polynomial.cyclotomic (2 * m.val) ℤ ∣ Polynomial.X ^ (2 * m.val) - 1 :=
      Polynomial.cyclotomic.dvd_X_pow_sub_one _ _
    have := map_dvd (Polynomial.eval₂RingHom (Int.castRingHom R) (d : R)) h1
    simpa using this
  exact ⟨h, Ideal.Quotient.factor_surjective h⟩
