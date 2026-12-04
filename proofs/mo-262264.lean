import OMAStatements.S_mo_262264

theorem OMA.solution : type_of% @OMA.S_mo_262264.main := by
  intro q φ
  refine (norm_sum_le _ _).trans ?_
  have : ∀ x ∈ (Finset.Icc 1 q).filter (fun x => Nat.Coprime x q),
      ‖Complex.exp ((φ x : ℂ) * Complex.I)‖ = 1 :=
    fun x _ => Complex.norm_exp_ofReal_mul_I (φ x)
  rw [Finset.sum_congr rfl this]
  simp
