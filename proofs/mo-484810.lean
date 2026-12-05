import OMAStatements.S_mo_484810

-- Problem: Can we write this function as a convolution product?
-- Upstream: formal-conjectures statements/mo-484810.lean:0 (declaration OMA.S_mo_484810.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
theorem OMA.solution : type_of% @OMA.S_mo_484810.main := by
  intro f hf
  have hμ : ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ).IsMultiplicative :=
    isMultiplicative_moebius.intCast
  have hζ : (ζ : ArithmeticFunction ℂ).IsMultiplicative := isMultiplicative_zeta.natCast
  refine ⟨ζ, ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) * f, hζ, hμ.mul hf, rfl, ?_, ?_⟩
  · rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  · intro n
    rw [ArithmeticFunction.mul_apply]
    rfl
