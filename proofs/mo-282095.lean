import OMAStatements.S_mo_282095
import Mathlib

open OMA.S_mo_282095

theorem key {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ n : ℕ, ∀ r : Finset V, r.card = n → (Winning G r ↔ nimber G r ≠ 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hr
    have hlt : ∀ v : r, (afterMove G r v).card < n := by
      intro v
      rw [← hr]
      exact lt_of_le_of_lt (Finset.card_filter_le _ _) (Finset.card_erase_lt_of_mem v.property)
    have hmex : ∀ values : Finset ℕ, mex values ≠ 0 ↔ 0 ∈ values := by
      intro values
      unfold mex
      constructor
      · intro h
        by_contra h0
        exact h (Nat.find_eq_zero _ |>.mpr h0)
      · intro h h0
        exact (Nat.find_eq_zero _ |>.mp h0) h
    have e1 : Winning G r ↔ ∃ v : r, ¬ Winning G (afterMove G r v) := by rw [Winning]
    have e2 : nimber G r ≠ 0 ↔ ∃ v : r, nimber G (afterMove G r v) = 0 := by
      rw [nimber, hmex]
      simp only [Finset.mem_image, Finset.mem_attach, true_and]
    rw [e1, e2]
    constructor
    · rintro ⟨v, hnot⟩
      refine ⟨v, ?_⟩
      by_contra h
      exact hnot ((ih _ (hlt v) _ rfl).mpr h)
    · rintro ⟨v, h0⟩
      exact ⟨v, fun hw => ((ih _ (hlt v) _ rfl).mp hw) h0⟩

theorem OMA.solution : type_of% @OMA.S_mo_282095.main := by
  intro V _ _ G _
  refine ⟨?_, fun chosen => key G _ _ rfl⟩
  intro chosen v hv
  ext w
  simp only [available, afterMove, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Finset.mem_insert, forall_eq_or_imp] at hv ⊢
  tauto
