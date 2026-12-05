import OMAStatements.S_mo_431657

open scoped Matrix

def son18E11 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
def son18E12 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
def son18E22 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]

def son18F (u v : Fin 2 → ℝ) : ℝ :=
  (1 - u 0 * v 0) ^ 2 + (u 0 * v 1) ^ 2 + (1 - u 1 * v 1) ^ 2 + (1 - u 0 * v 0) ^ 2 + (1 - u 1 * v 1) ^ 2

lemma son18_sum (u v : Fin 2 → ℝ) :
    (∑ i, ((![1, 0, 1, 1, 1] : Fin 5 → ℝ) i - u ⬝ᵥ ((![son18E11, son18E12, son18E22, son18E11, son18E22] : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ) i *ᵥ v)) ^ 2) = son18F u v := by
  simp [Fin.sum_univ_succ, son18F, son18E11, son18E12, son18E22, Matrix.mulVec, dotProduct]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_431657.main := by
  refine ⟨2, 2, 5, ![son18E11, son18E12, son18E22, son18E11, son18E22], ![1, 0, 1, 1, 1], by norm_num, ?_⟩
  rintro ⟨x, y, hxy⟩
  simp only [son18_sum] at hxy
  have hpos : 0 < son18F x y := by
    by_contra hle
    have h0 : son18F x y = 0 := le_antisymm (not_lt.mp hle) (by unfold son18F; positivity)
    unfold son18F at h0
    have a1 : x 0 * y 0 = 1 := by nlinarith [sq_nonneg (1 - x 0 * y 0), sq_nonneg (x 0 * y 1), sq_nonneg (1 - x 1 * y 1)]
    have a2 : x 0 * y 1 = 0 := by nlinarith [sq_nonneg (1 - x 0 * y 0), sq_nonneg (x 0 * y 1), sq_nonneg (1 - x 1 * y 1)]
    have a3 : x 1 * y 1 = 1 := by nlinarith [sq_nonneg (1 - x 0 * y 0), sq_nonneg (x 0 * y 1), sq_nonneg (1 - x 1 * y 1)]
    have hx0 : x 0 ≠ 0 := fun h => by rw [h] at a1; simp at a1
    have : y 1 = 0 := by
      rcases mul_eq_zero.mp a2 with h | h
      · exact absurd h hx0
      · exact h
    rw [this] at a3; simp at a3
  set c := son18F x y with hc
  set m : ℝ := 1 / c + 1 with hm
  have hm1 : 1 < m := by have : 0 < 1 / c := by positivity
                         linarith
  have hm0 : 0 < m := by linarith
  have h := hxy ![1, m] ![1, 1 / m]
  have hval : son18F ![1, m] ![1, 1 / m] = (1 / m) ^ 2 := by
    unfold son18F
    simp
    field_simp
    ring
  rw [hval] at h
  have h2 : (1 / m) ^ 2 < c := by
    have : 1 / m < c := by
      rw [div_lt_iff₀ hm0]
      have : 1 / c < m := by linarith
      rw [div_lt_iff₀ hpos] at this
      linarith
    have h1 : 1 / m < 1 := by rw [div_lt_one hm0]; exact hm1
    have : 0 < 1 / m := by positivity
    nlinarith
  linarith
