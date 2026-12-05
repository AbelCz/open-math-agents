import OMAStatements.S_mo_450236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hdot : ∀ i j : Fin 4, OMA.S_mo_450236.dot i j = (∑ k, OMA.S_mo_450236.vertices i k * OMA.S_mo_450236.vertices j k) / 3 := by
    intro i j
    unfold OMA.S_mo_450236.dot OMA.S_mo_450236.unitVertex
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    have h2 : Real.sqrt 3 ^ 2 = 3 := by rw [sq]; exact h3
    rw [h2]; ring
  have hrad : OMA.S_mo_450236.radius > 0 := by
    unfold OMA.S_mo_450236.radius
    have : 0 < Real.arccos (-1/3) := by
      rw [Real.arccos_pos]; norm_num
    positivity
  refine ⟨fun i => ?_, hrad, fun i j hij => ?_⟩
  · rw [hdot]
    fin_cases i <;> simp [OMA.S_mo_450236.vertices, Fin.sum_univ_three] <;> norm_num
  · have hd : OMA.S_mo_450236.dot i j = -1/3 := by
      rw [hdot]
      fin_cases i <;> fin_cases j <;> simp_all [OMA.S_mo_450236.vertices, Fin.sum_univ_three] <;> norm_num
    refine ⟨hd, ?_⟩
    rw [hd]
    unfold OMA.S_mo_450236.radius
    have : 0 < Real.arccos (-1/3) := by
      rw [Real.arccos_pos]; norm_num
    have h' : Real.arccos (-1/3) ≠ 0 := this.ne'
    have : (-1/3 : ℝ) = -(1/3) := by norm_num
    rw [this]
    rw [this] at h'
    field_simp
