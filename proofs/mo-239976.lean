import OMAStatements.S_mo_239976
import Mathlib

open Polynomial OMA.S_mo_239976

theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  intro n p lo hi x hx
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i =>
    IsAlgebraic.isIntegral ⟨p i, (hx i).1.ne_zero, (hx i).2.2.2.1⟩
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range x)
  haveI : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
  let pb : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  let xk : Fin n → K := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  refine ⟨(pb.gen : ℝ), pb.dim,
    Matrix.of fun i j => pb.basis.repr (xk i) j, ?_, ?_, ?_, ?_⟩
  · exact (IsIntegral.of_finite ℚ pb.gen).map K.val
  · rw [← IntermediateField.minpoly_eq]; exact pb.natDegree_minpoly
  · intro i
    have h1 := pb.basis.sum_repr (xk i)
    have h2 : (xk i : ℝ) = ((∑ j, pb.basis.repr (xk i) j • pb.basis j : K) : ℝ) := by rw [h1]
    rw [show x i = (xk i : ℝ) from rfl, h2]
    simp [pb.basis_eq_pow, Rat.smul_def]
  · have hli : LinearIndependent ℚ x ↔ LinearIndependent ℚ xk := by
      rw [show x = K.val ∘ xk from rfl]
      exact (LinearMap.linearIndependent_iff (K.val.toLinearMap) (LinearMap.ker_eq_bot.2 K.val.injective))
    have hli2 : LinearIndependent ℚ xk ↔
        LinearIndependent ℚ (fun i => pb.basis.equivFun (xk i)) := by
      exact (LinearMap.linearIndependent_iff (pb.basis.equivFun.toLinearMap)
        (LinearEquiv.ker _)).symm
    rw [hli, hli2, linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_row]
    simp only [Fintype.card_fin]
    rw [eq_comm]
    rfl
