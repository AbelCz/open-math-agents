import OMAStatements.S_mo_370883
import Mathlib

open OMA.S_mo_370883 Polynomial

def DD : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]
def EE : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

lemma comb (s t : ℝ) : s • DD + t • EE = !![s, t, 0; t, 0, t; 0, t, -s] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [DD, EE]

lemma charp (s t : ℝ) : (!![s, t, 0; t, 0, t; 0, t, -s] : Matrix (Fin 3) (Fin 3) ℝ).charpoly
    = X ^ 3 - C (s ^ 2 + 2 * t ^ 2) * X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply]
  simp only [C_add, C_mul, C_pow, map_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_370883.main := by
  have hli : LinearIndependent ℝ ![DD, EE] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    rw [comb] at h
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 0) 1
    simp at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨Submodule.span ℝ (Set.range ![DD, EE]), ?_, ?_, ?_⟩
  · rw [finrank_span_eq_card hli]; simp
  · intro A hA
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hA
    simp only [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [comb]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose]
    · simp [Matrix.trace, Fin.sum_univ_three]
  · intro A hA hne
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hA
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hne ⊢
    rw [comb] at hne ⊢
    rw [charp]
    have hpos : 0 < c 0 ^ 2 + 2 * c 1 ^ 2 := by
      by_contra hcon
      have h0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      have h1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      apply hne
      rw [h0, h1]; ext i j; fin_cases i <;> fin_cases j <;> simp
    set r := Real.sqrt (c 0 ^ 2 + 2 * c 1 ^ 2) with hr
    have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
    have hrr : r * r = c 0 ^ 2 + 2 * c 1 ^ 2 := Real.mul_self_sqrt hpos.le
    refine ⟨-r, 0, r, by linarith, hrpos, ?_⟩
    have : C (c 0 ^ 2 + 2 * c 1 ^ 2) = C (r * r) := by rw [hrr]
    rw [this]
    simp only [map_neg, C_mul, map_zero]
    ring
