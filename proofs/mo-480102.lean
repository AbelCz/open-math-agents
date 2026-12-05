import OMAStatements.S_mo_480102
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_480102.main := by
  intro k N M c X label upper w hc hup x approx
  classical
  have happrox : approx = ∑ a : Fin k → Fin N,
      if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0 := by
    have h1 : ∀ b : Fin k → Fin M, (∏ i, ∑ a : Fin N, if label a = b i then w i a else 0) =
        ∑ a : Fin k → Fin N, if b = label ∘ a then ∏ i, w i (a i) else 0 := by
      intro b
      rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (Fin N)))
        (fun i a => if label a = b i then w i a else 0)]
      rw [Fintype.piFinset_univ]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_ite_zero]
      congr 1
      apply propext
      constructor
      · intro h; funext i; exact (h i (Finset.mem_univ i)).symm
      · intro h i _; rw [h]; rfl
    show (∑ b : Fin k → Fin M, if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0 else 0) = _
    simp only [h1]
    have h2 : ∀ b : Fin k → Fin M, (if (∏ i, upper (b i)) ≤ X then
        ∑ a : Fin k → Fin N, (if b = label ∘ a then ∏ i, w i (a i) else 0) else 0) =
        ∑ a : Fin k → Fin N, if (∏ i, upper (b i)) ≤ X then
          (if b = label ∘ a then ∏ i, w i (a i) else 0) else 0 := by
      intro b
      split_ifs
      · rfl
      · simp
    simp only [h2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (label ∘ a)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [happrox, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hx : x a = ∏ i, (((a i).val : ℝ) + 1) := rfl
  have hxU : x a ≤ ∏ i, upper (label (a i)) := by
    rw [hx]
    apply Finset.prod_le_prod
    · intro i _; positivity
    · intro i _; exact (hup (a i)).1
  have hUc : ∏ i, upper (label (a i)) ≤ c ^ k * x a := by
    rw [hx]
    calc ∏ i, upper (label (a i)) ≤ ∏ i, (c * (((a i).val : ℝ) + 1)) := by
          apply Finset.prod_le_prod
          · intro i _
            have := (hup (a i)).1
            have : (0:ℝ) < ((a i).val : ℝ) + 1 := by positivity
            linarith
          · intro i _; exact (hup (a i)).2
      _ = c ^ k * ∏ i, (((a i).val : ℝ) + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases h1 : x a ≤ X
  · by_cases h2 : (∏ i, upper (label (a i))) ≤ X
    · simp only [h1, h2, if_true, sub_self, abs_zero]
      split_ifs <;> simp
    · have h3 : X < c ^ k * x a := by
        have := not_le.mp h2
        linarith
      simp [h1, h2, h3]
  · have h2 : ¬ (∏ i, upper (label (a i))) ≤ X := fun h => h1 (hxU.trans h)
    simp [h1, h2]
