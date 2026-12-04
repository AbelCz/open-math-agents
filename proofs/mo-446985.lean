import OMAStatements.S_mo_446985
import Mathlib

namespace Fab3
open OMA.S_mo_446985

theorem run_add (ord c : List ℕ) (s t : ℕ) :
    run ord c (s + t) = (run ord c s).bind (fun c' => run ord c' t) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [← add_assoc]
    simp only [run]
    rw [ih, Option.bind_assoc]

theorem pmm_of_cycle (ord c : List ℕ) (p : ℕ) (hp : 0 < p) (h : run ord c p = some c)
    (hlt : ∀ t < p, (run ord c t).isSome = true) : IsPMM ord c := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < p
    · exact hlt t ht
    · have e : t = p + (t - p) := by omega
      rw [e, run_add, h]
      simp only [Option.bind_some]
      exact ih (t - p) (by omega)

end Fab3

open Fab3 OMA.S_mo_446985 in
theorem OMA.solution : type_of% @OMA.S_mo_446985.main := by
  intro M hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · exact ⟨[2, 1], [2, 0], by decide, rfl,
      pmm_of_cycle _ _ 2 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨[2, 4, 3, 1], [1, 1, 2, 1], by decide, rfl,
      pmm_of_cycle _ _ 6 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨[4, 3, 2, 6, 5, 1], [3, 2, 2, 1, 1, 1], by decide, rfl,
      pmm_of_cycle _ _ 8 (by norm_num) (by decide) (by decide)⟩
  · exact ⟨[7, 1, 6, 3, 4, 5, 2, 8], [5, 1, 3, 2, 4, 1, 1, 1], by decide, rfl,
      pmm_of_cycle _ _ 12 (by norm_num) (by decide) (by decide)⟩
