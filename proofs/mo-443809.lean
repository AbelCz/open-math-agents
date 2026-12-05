import OMAStatements.S_mo_443809
import Mathlib

open OMA.S_mo_443809

lemma mem_spec (c μ : ℂ) (h : μ = 1 - c ∨ μ = 1 + c) :
    μ ∈ spectrum ℂ (1 - c • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  intro hu
  have e : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ)) μ - (1 - c • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ))
      = !![μ - (1 - c), 0; 0, μ - (1 + c)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal] <;> ring
  rw [e, Matrix.det_fin_two_of] at hu
  have : (μ - (1 - c)) * (μ - (1 + c)) - 0 * 0 = 0 := by
    rcases h with rfl | rfl <;> ring
  rw [this] at hu
  exact not_isUnit_zero hu

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  have hu : IsUnit (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    norm_num
  obtain ⟨c, hc⟩ := h 2 _ hu
  have h1 := hc _ (mem_spec c (1 - c) (Or.inl rfl))
  have h2 := hc _ (mem_spec c (1 + c) (Or.inr rfl))
  have : ‖(2 : ℂ)‖ ≤ ‖1 - c‖ + ‖1 + c‖ := by
    calc ‖(2 : ℂ)‖ = ‖(1 - c) + (1 + c)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  simp at this
  linarith
