import OMAStatements.S_mo_72584
import Mathlib

namespace Fab3
open OMA.S_mo_72584

theorem key {A : Type*} [CommRing A] [Algebra ℝ A] (P Q : HamiltonianMap A)
    (hP : IsPoisson P) (hQ : IsPoisson Q) (hPQ : IsPoisson (P + Q)) (f g h : A) :
    tensorLieDerivative (Q f) P g h = -tensorLieDerivative (P f) Q g h ∧
    ⁅Q f, P g⁆ h = P (Q f g) h + tensorLieDerivative (Q f) P g h ∧
    ⁅Q f, P g⁆ h = -Q (P g f) h - tensorLieDerivative (P g) Q f h := by
  have h1 := congrArg (fun D : Derivation ℝ A A => D h) (hP.2 f g)
  have h2 := congrArg (fun D : Derivation ℝ A A => D h) (hQ.2 f g)
  have h3 := congrArg (fun D : Derivation ℝ A A => D h) (hPQ.2 f g)
  simp only [Derivation.commutator_apply, LinearMap.add_apply, Derivation.coe_add,
    Pi.add_apply, map_add] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · simp only [tensorLieDerivative]
    linear_combination h3 - h1 - h2
  · simp only [tensorLieDerivative, Derivation.commutator_apply]
    ring
  · simp only [tensorLieDerivative, Derivation.commutator_apply]
    ring

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_72584.main := by
  intro E _ _ _ G _ _ _ _ _ _ P Q hP hQ hPQ f g h
  exact Fab3.key P Q hP hQ hPQ f g h
