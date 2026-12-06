import OMAStatements.S_mo_60829
import Mathlib

open OMA.S_mo_60829

def trailToSig {V : Type*} [DecidableEq V] {E : Finset (V × V)} {s : Finset (V × V)} {v : V}
    (hv : ∃ w, (v, w) ∈ E) :
    Trail E s v → Σ w : Outgoing s v, Trail E (s.erase (v, w.1)) w.1
  | .stop h => (h hv.choose hv.choose_spec).elim
  | .step w hw t => ⟨⟨w, hw⟩, t⟩

def trailEquiv {V : Type*} [DecidableEq V] {E : Finset (V × V)} {s : Finset (V × V)} {v : V}
    (hv : ∃ w, (v, w) ∈ E) :
    Trail E s v ≃ Σ w : Outgoing s v, Trail E (s.erase (v, w.1)) w.1 where
  toFun := trailToSig hv
  invFun := fun p => Trail.step p.1.1 p.1.2 p.2
  left_inv := by
    intro t
    cases t with
    | stop h => exact (h hv.choose hv.choose_spec).elim
    | step w hw t => rfl
  right_inv := by
    rintro ⟨⟨w, hw⟩, t⟩
    rfl

lemma trail_sink {V : Type*} [DecidableEq V] {E : Finset (V × V)} {s : Finset (V × V)} {v : V}
    (hs : s ⊆ E) (h : ∀ w, (v, w) ∉ E) : Nat.card (Trail E s v) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Trail.stop h⟩⟩
  intro a b
  cases a with
  | stop h1 =>
    cases b with
    | stop h2 => rfl
    | step w hw t => exact (h w (hs hw)).elim
  | step w hw t => exact (h w (hs hw)).elim

lemma trail_finite {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) :
    ∀ n : ℕ, ∀ (s : Finset (V × V)), s.card = n → s ⊆ E → ∀ v : V, Finite (Trail E s v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs v
    by_cases hv : ∃ w, (v, w) ∈ E
    · haveI : ∀ w : Outgoing s v, Finite (Trail E (s.erase (v, w.1)) w.1) := by
        intro w
        refine ih (s.erase (v, w.1)).card ?_ _ rfl ?_ _
        · rw [← hn]; exact Finset.card_erase_lt_of_mem w.2
        · exact (Finset.erase_subset _ _).trans hs
      exact Finite.of_equiv _ (trailEquiv hv).symm
    · push_neg at hv
      have := trail_sink hs hv
      exact Nat.finite_of_card_ne_zero (by rw [this]; exact one_ne_zero)

theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  refine ⟨fun s hs v => ⟨trail_finite E _ s rfl hs v, ?_⟩, ?_⟩
  · by_cases hv : ∃ w, (v, w) ∈ E
    · have hn : ¬ ∀ w, (v, w) ∉ E := by push_neg; exact hv
      rw [if_neg hn]
      haveI : ∀ w : Outgoing s v, Finite (Trail E (s.erase (v, w.1)) w.1) := by
        intro w
        exact trail_finite E _ _ rfl ((Finset.erase_subset _ _).trans hs) _
      rw [Nat.card_congr (trailEquiv hv), Nat.card_sigma]
    · push_neg at hv
      rw [if_pos hv]
      exact trail_sink hs hv
  · rw [Finset.card_powerset]
