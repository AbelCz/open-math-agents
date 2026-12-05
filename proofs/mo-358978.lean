import OMAStatements.S_mo_358978
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Problem: For which classes of metric spaces can we prove that quasi-isometry is an equivalence relation in ZF?
-- Upstream: formal-conjectures statements/mo-358978.lean:0 (declaration OMA.S_mo_358978.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_358978 in
theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _
    refine ⟨id, 1, 0, 0, le_rfl, le_rfl, le_rfl, ?_, ?_⟩
    · intro x y; simp
    · intro z; exact ⟨z, by simp⟩
  · intro M₁ M₂ _ _ ⟨φ, A, B, C, hA, hB, hC, hφ, hsurj⟩
    classical
    choose ψ hψ using hsurj
    have hApos : 0 < A := by linarith
    have hk : 1 / A * A = 1 := by field_simp
    have hk1 : 1 / A ≤ 1 := by rw [div_le_one hApos]; exact hA
    have hk0 : 0 < 1 / A := by positivity
    refine ⟨ψ, A, A * (2 * C + B), A * (C + B), hA, by positivity, by positivity, ?_, ?_⟩
    · intro z w
      have hU := (hφ (ψ z) (ψ w)).2
      have hL := (hφ (ψ z) (ψ w)).1
      have t1 := hψ z
      have t2 := hψ w
      have tri1 := dist_triangle4 z (φ (ψ z)) (φ (ψ w)) w
      have tri2 := dist_triangle4 (φ (ψ z)) z w (φ (ψ w))
      rw [dist_comm (φ (ψ w)) w] at tri1
      rw [dist_comm (φ (ψ z)) z] at tri2
      have hD := dist_nonneg (x := ψ z) (y := ψ w)
      constructor
      · have e1 : 1 / A * dist z w ≤ 1 / A * (2 * C + A * dist (ψ z) (ψ w) + B) :=
          mul_le_mul_of_nonneg_left (by linarith) hk0.le
        have e2 : 1 / A * (2 * C + A * dist (ψ z) (ψ w) + B)
            = 1 / A * (2 * C + B) + (1 / A * A) * dist (ψ z) (ψ w) := by ring
        rw [hk] at e2
        have e3 : 1 / A * (2 * C + B) ≤ 1 * (2 * C + B) :=
          mul_le_mul_of_nonneg_right hk1 (by positivity)
        have e4 : (2 * C + B) ≤ A * (2 * C + B) := by nlinarith
        linarith
      · have e1 : A * (1 / A * dist (ψ z) (ψ w) - B) ≤ A * dist (φ (ψ z)) (φ (ψ w)) :=
          mul_le_mul_of_nonneg_left hL hApos.le
        have e2 : A * (1 / A * dist (ψ z) (ψ w) - B)
            = (A * (1 / A)) * dist (ψ z) (ψ w) - A * B := by ring
        have e3 : A * (1 / A) = 1 := by rw [mul_comm]; exact hk
        rw [e3] at e2
        have e5 : A * dist (φ (ψ z)) (φ (ψ w)) ≤ A * (dist z w + 2 * C) :=
          mul_le_mul_of_nonneg_left (by linarith) hApos.le
        nlinarith
    · intro x
      refine ⟨φ x, ?_⟩
      have t := hψ (φ x)
      have hL := (hφ (ψ (φ x)) x).1
      rw [dist_comm (φ (ψ (φ x))) (φ x)] at hL
      have hL' : 1 / A * dist (ψ (φ x)) x ≤ C + B := by linarith
      have e1 : A * (1 / A * dist (ψ (φ x)) x) ≤ A * (C + B) :=
        mul_le_mul_of_nonneg_left hL' hApos.le
      have e3 : A * (1 / A) = 1 := by rw [mul_comm]; exact hk
      rw [← mul_assoc, e3, one_mul] at e1
      rw [dist_comm]; exact e1
  · intro M₁ M₂ M₃ _ _ _ ⟨φ, A1, B1, C1, hA1, hB1, hC1, hφ, hs1⟩ ⟨ψ, A2, B2, C2, hA2, hB2, hC2, hψ, hs2⟩
    have hA1p : 0 < A1 := by linarith
    have hA2p : 0 < A2 := by linarith
    have hk2 : 1 / A2 ≤ 1 := by rw [div_le_one hA2p]; exact hA2
    have hk20 : 0 < 1 / A2 := by positivity
    refine ⟨ψ ∘ φ, A1 * A2, A2 * B1 + B2 + B1, C2 + A2 * C1 + B2, ?_, by positivity, by positivity, ?_, ?_⟩
    · nlinarith
    · intro x y
      have a1 := hφ x y
      have a2 := hψ (φ x) (φ y)
      have hform : 1 / (A1 * A2) = 1 / A2 * (1 / A1) := by field_simp
      simp only [Function.comp]
      constructor
      · have e1 : 1 / A2 * (1 / A1 * dist x y - B1) ≤ 1 / A2 * dist (φ x) (φ y) :=
          mul_le_mul_of_nonneg_left a1.1 hk20.le
        have e3 : 1 / A2 * B1 ≤ 1 * B1 := mul_le_mul_of_nonneg_right hk2 hB1
        rw [hform]
        nlinarith
      · have e1 : A2 * dist (φ x) (φ y) ≤ A2 * (A1 * dist x y + B1) :=
          mul_le_mul_of_nonneg_left a1.2 hA2p.le
        nlinarith
    · intro z
      obtain ⟨y, hy⟩ := hs2 z
      obtain ⟨x, hx⟩ := hs1 y
      refine ⟨x, ?_⟩
      have a2 := (hψ y (φ x)).2
      have e1 : A2 * dist y (φ x) ≤ A2 * C1 := mul_le_mul_of_nonneg_left hx hA2p.le
      have tri := dist_triangle z (ψ y) (ψ (φ x))
      simp only [Function.comp]
      linarith
