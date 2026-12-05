import OMAStatements.S_mo_326198

-- Problem: Lie structure over $R$-module
-- Upstream: formal-conjectures statements/mo-326198.lean:0 (declaration OMA.S_mo_326198.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_326198 MulOpposite in
theorem OMA.solution : type_of% @OMA.S_mo_326198.main := by
  intro R L _ _ _
  have hι : ∀ x : L, toEnveloping R L (TensorAlgebra.ι R x) = UniversalEnvelopingAlgebra.ι R x :=
    fun x => rfl
  have hc : ∀ x y : L, envelopingBracket R L x y =
      UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y
        - UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x := by
    intro x y
    show toEnveloping R L (TensorAlgebra.ι R ⁅x, y⁆) = _
    letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
    letI : LieAlgebra R (UniversalEnvelopingAlgebra R L) := LieAlgebra.ofAssociativeAlgebra
    rw [hι, LieHom.map_lie, Ring.lie_def]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    show toEnveloping R L (TensorAlgebra.ι R ⁅x, x⁆) = 0
    simp
  · intro x y u v t
    show envelopingBracket R L x y * toEnveloping R L (t * (TensorAlgebra.ι R u * TensorAlgebra.ι R v
        - TensorAlgebra.ι R v * TensorAlgebra.ι R u)) =
      toEnveloping R L ((TensorAlgebra.ι R x * TensorAlgebra.ι R y
        - TensorAlgebra.ι R y * TensorAlgebra.ι R x) * t) * envelopingBracket R L u v
    simp only [map_mul, map_sub, hι, hc]
    noncomm_ring
  · intro x y z
    show (envelopingBracket R L x y * toEnveloping R L (TensorAlgebra.ι R z) -
        toEnveloping R L (TensorAlgebra.ι R z) * envelopingBracket R L x y) +
      (envelopingBracket R L y z * toEnveloping R L (TensorAlgebra.ι R x) -
        toEnveloping R L (TensorAlgebra.ι R x) * envelopingBracket R L y z) +
      (envelopingBracket R L z x * toEnveloping R L (TensorAlgebra.ι R y) -
        toEnveloping R L (TensorAlgebra.ι R y) * envelopingBracket R L z x) = 0
    simp only [hι, hc]
    noncomm_ring
