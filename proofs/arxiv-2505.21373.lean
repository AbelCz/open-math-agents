import OMAStatements.S_arxiv_2505_21373
import Mathlib

open OMA.S_arxiv_2505_21373 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373.main := by
  intro A A' hA hA' _ _
  have hinv : ∀ B : Matrix (Fin 2) (Fin 2) ℤ, B.det = 1 →
      J * B⁻¹ * J = !![B 0 0, -B 1 0; -B 0 1, B 1 1] := by
    intro B h
    rw [Matrix.inv_def, h, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hprod : ∀ (B : Matrix (Fin 2) (Fin 2) ℤ) (n k : ℤ), DbNeg n * B * DaPow k =
      !![B 0 0, B 0 0 * k + B 0 1; n * B 0 0 + B 1 0,
        (n * B 0 0 + B 1 0) * k + (n * B 0 1 + B 1 1)] := by
    intro B n k
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> try ring
  have hstep : ∀ B C : Matrix (Fin 2) (Fin 2) ℤ, B.det = 1 → OneStep B C →
      C.det = 1 ∧ C 0 0 = B 0 0 ∧
        (Int.ModEq (B 0 0) (B 1 0) (C 1 0) ∨ Int.ModEq (B 0 0) (B 1 0 * C 1 0) 1) := by
    rintro B C hB (⟨n, k, rfl⟩ | rfl)
    · have dB := hB
      rw [Matrix.det_fin_two] at dB
      rw [hprod]
      refine ⟨?_, rfl, Or.inl ?_⟩
      · rw [Matrix.det_fin_two]
        show B 0 0 * ((n * B 0 0 + B 1 0) * k + (n * B 0 1 + B 1 1)) -
          (B 0 0 * k + B 0 1) * (n * B 0 0 + B 1 0) = 1
        linear_combination dB
      · show Int.ModEq (B 0 0) (B 1 0) (n * B 0 0 + B 1 0)
        rw [Int.modEq_iff_dvd]
        exact ⟨n, by ring⟩
    · have dB := hB
      rw [Matrix.det_fin_two] at dB
      rw [hinv B hB]
      refine ⟨?_, rfl, Or.inr ?_⟩
      · rw [Matrix.det_fin_two]
        show B 0 0 * B 1 1 - (-B 1 0) * (-B 0 1) = 1
        linear_combination dB
      · show Int.ModEq (B 0 0) (B 1 0 * (-B 0 1)) 1
        rw [Int.modEq_iff_dvd]
        exact ⟨B 1 1, by linear_combination (-1 : ℤ) * dB⟩
  have single : ∀ B C : Matrix (Fin 2) (Fin 2) ℤ, B.det = 1 → C.det = 1 → B 0 0 = C 0 0 →
      Int.ModEq (B 0 0) (B 1 0) (C 1 0) → OneStep B C := by
    intro B C dB dC e h
    rw [Matrix.det_fin_two] at dB dC
    obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.1 h
    have hC00 : C 0 0 = B 0 0 := e.symm
    have hC10 : C 1 0 = B 1 0 + B 0 0 * n := by linarith
    rw [hC00, hC10] at dC
    left
    refine ⟨n, (n * B 0 1 + B 1 1) * C 0 1 - B 0 1 * C 1 1, ?_⟩
    rw [hprod]
    ext i j
    fin_cases i <;> fin_cases j
    · show C 0 0 = B 0 0
      exact hC00
    · show C 0 1 = B 0 0 * ((n * B 0 1 + B 1 1) * C 0 1 - B 0 1 * C 1 1) + B 0 1
      linear_combination B 0 1 * dC - C 0 1 * dB
    · show C 1 0 = n * B 0 0 + B 1 0
      linear_combination hC10
    · show C 1 1 = (n * B 0 0 + B 1 0) * ((n * B 0 1 + B 1 1) * C 0 1 - B 0 1 * C 1 1) +
        (n * B 0 1 + B 1 1)
      linear_combination (n * B 0 1 + B 1 1) * dC - C 1 1 * dB
  constructor
  · intro h
    have fwd : ∀ B : Matrix (Fin 2) (Fin 2) ℤ, Relation.ReflTransGen OneStep A B →
        B.det = 1 ∧ B 0 0 = A 0 0 ∧
        (Int.ModEq (A 0 0) (A 1 0) (B 1 0) ∨ Int.ModEq (A 0 0) (A 1 0 * B 1 0) 1) := by
      intro B hB
      induction hB with
      | refl => exact ⟨hA, rfl, Or.inl (Int.ModEq.refl _)⟩
      | @tail b c _ hbc ih =>
        obtain ⟨d, e, m⟩ := ih
        obtain ⟨d', e', m'⟩ := hstep _ _ d hbc
        rw [e] at m'
        refine ⟨d', e'.trans e, ?_⟩
        rcases m with m | m <;> rcases m' with m' | m'
        · exact Or.inl (m.trans m')
        · exact Or.inr ((m.mul_right _).trans m')
        · exact Or.inr (((m'.symm).mul_left _).trans m)
        · left
          have a1 : Int.ModEq (A 0 0) (A 1 0) (A 1 0 * b 1 0 * c 1 0) := by
            have := (m'.mul_left (A 1 0)).symm
            rwa [mul_one, ← mul_assoc] at this
          have a2 : Int.ModEq (A 0 0) (A 1 0 * b 1 0 * c 1 0) (c 1 0) := by
            have := m.mul_right (c 1 0)
            rwa [one_mul] at this
          exact a1.trans a2
    have inv := fwd A' h
    exact ⟨inv.2.1.symm, inv.2.2⟩
  · rintro ⟨e, h | h⟩
    · exact Relation.ReflTransGen.single (single A A' hA hA' e h)
    · have st : OneStep A (J * A⁻¹ * J) := Or.inr rfl
      obtain ⟨dC, eC, -⟩ := hstep A _ hA st
      have c10 : (J * A⁻¹ * J) 1 0 = -A 0 1 := by rw [hinv A hA]; rfl
      have dA := hA
      rw [Matrix.det_fin_two] at dA
      have g : Int.ModEq (A 0 0) (A 1 0 * (-A 0 1)) 1 := by
        rw [Int.modEq_iff_dvd]
        exact ⟨A 1 1, by linear_combination (-1 : ℤ) * dA⟩
      have a1 : Int.ModEq (A 0 0) (-A 0 1) (-A 0 1 * (A 1 0 * A' 1 0)) := by
        have := (h.mul_left (-A 0 1)).symm
        rwa [mul_one] at this
      have a2 : Int.ModEq (A 0 0) (-A 0 1 * (A 1 0 * A' 1 0)) (A' 1 0) := by
        have := g.mul_right (A' 1 0)
        rw [one_mul] at this
        rw [show -A 0 1 * (A 1 0 * A' 1 0) = A 1 0 * (-A 0 1) * A' 1 0 by ring]
        exact this
      refine (Relation.ReflTransGen.single st).tail
        (single _ A' dC hA' (eC.trans e) ?_)
      rw [eC, c10]
      exact a1.trans a2
