import OMAStatements.S_mo_210237
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  have h1 : ∀ (α : Type _) (z : α) (step : ℕ → α → α) (n : ℕ),
      ((OMA.S_mo_210237.stepPair step)^[n] (0, z)).1 = n := by
    intro α z step n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp [OMA.S_mo_210237.stepPair, ih]
  refine ⟨fun α z step => ⟨rfl, h1 α z step, fun n => ?_, fun n => ?_⟩, fun α z step n => ?_⟩
  · rw [Function.iterate_succ_apply']
    simp [OMA.S_mo_210237.stepPair, h1 α z step n]
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp [OMA.S_mo_210237.stepPair, h1 α z step n, ih]
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      show step (Nat.rec z (fun _ => step) n) = _
      rw [ih]
