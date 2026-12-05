import OMAStatements.S_mo_448993

-- Problem: Are the following two characterisations of symplectic modules, using the language of form rings, the same?
-- Upstream: formal-conjectures statements/mo-448993.lean:0 (declaration OMA.S_mo_448993.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_448993 in
theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  refine ⟨0, by simp, ⟨fun inst => ?_⟩⟩
  let ρ : Aᵐᵒᵖ →+* AddMonoid.End K := Module.toAddMonoidEnd Aᵐᵒᵖ K
  have hcomm : ∀ φ ψ : AddMonoid.End K, φ * ψ = ψ * φ := by
    intro φ ψ
    ext x
    have hx : ∀ z : K, z = 0 ∨ z = 1 := by decide
    show φ (ψ x) = ψ (φ x)
    rcases hx x with rfl | rfl
    · simp
    · rcases hx (ψ 1) with h1 | h1 <;> rcases hx (φ 1) with h2 | h2 <;> simp [h1, h2]
  let e12 : A := Matrix.of ![![0, 1], ![0, 0]]
  let e21 : A := Matrix.of ![![0, 0], ![1, 0]]
  have hsum : e12 * e21 + e21 * e12 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e12, e21, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : ρ (MulOpposite.op (e12 * e21)) + ρ (MulOpposite.op (e21 * e12)) = 1 := by
    rw [← map_add, ← MulOpposite.op_add, hsum]; simp
  have h2 : ρ (MulOpposite.op (e12 * e21)) = ρ (MulOpposite.op (e21 * e12)) := by
    have := hcomm (ρ (MulOpposite.op e12)) (ρ (MulOpposite.op e21))
    simpa [← map_mul, ← MulOpposite.op_mul] using this.symm
  rw [h2] at h1
  have h3 : ρ (MulOpposite.op (e21 * e12)) 1 + ρ (MulOpposite.op (e21 * e12)) 1 = 1 := by
    have := congrArg (fun φ : AddMonoid.End K => φ 1) h1
    exact this
  have hx : ∀ z : K, z + z = 0 := by decide
  rw [hx] at h3
  exact absurd h3 (by decide)
