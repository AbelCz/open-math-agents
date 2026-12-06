import OMAStatements.S_mo_462624
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  have key : (OMA.S_mo_462624.M n a B).transpose * OMA.S_mo_462624.Ω n * OMA.S_mo_462624.M n a B =
      Matrix.fromBlocks 0 (Matrix.of fun (_ : Unit) (j : Fin n ⊕ Fin n) => Sum.elim 0 (fun i => -a i) j)
        (Matrix.of fun (i : Fin n ⊕ Fin n) (_ : Unit) => Sum.elim 0 a i)
        (Matrix.fromBlocks 0 (-1) 1 (B - B.transpose)) := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [OMA.S_mo_462624.M, OMA.S_mo_462624.Ω, Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.sub_apply] <;> ring
  rw [key]
  unfold OMA.S_mo_462624.Ω
  rw [Matrix.fromBlocks_inj, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨_, h1, h2, _, _, _, h3⟩
    refine ⟨?_, ?_⟩
    · funext i
      have := congrFun (congrFun h2 (Sum.inr i)) ()
      simpa using this
    · have := sub_eq_zero.1 h3
      exact this.symm
  · rintro ⟨h1, h2⟩
    refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
    · ext i j
      rcases j with j | j <;> simp [h1]
    · ext i j
      rcases i with i | i <;> simp [h1]
    · rw [h2]; simp
