import OMAStatements.S_mo_60829

open OMA.S_mo_60829

universe u

def trailEquiv {V : Type u} [DecidableEq V] (E s : Finset (V × V)) (v : V) :
    Trail E s v ≃ PLift (∀ w, (v, w) ∉ E) ⊕
      (Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val) where
  toFun t := match t with
    | .stop h => Sum.inl ⟨h⟩
    | .step w hw t => Sum.inr ⟨⟨w, hw⟩, t⟩
  invFun x := match x with
    | Sum.inl h => .stop h.down
    | Sum.inr ⟨w, t⟩ => .step w.val w.property t
  left_inv t := by cases t <;> rfl
  right_inv x := by
    rcases x with h | ⟨w, t⟩
    · rfl
    · rfl

lemma trail_finite {V : Type u} [Fintype V] [DecidableEq V] (E : Finset (V × V)) :
    ∀ (n : ℕ) (s : Finset (V × V)) (v : V), s.card = n → Finite (Trail E s v) := by
  intro n
  induction n with
  | zero =>
    intro s v hs
    have : IsEmpty (Outgoing s v) := ⟨fun w => by
      have := Finset.card_pos.mpr ⟨_, w.2⟩
      omega⟩
    exact Finite.of_equiv _ (trailEquiv E s v).symm
  | succ n ih =>
    intro s v hs
    haveI : ∀ w : Outgoing s v, Finite (Trail E (s.erase (v, w.val)) w.val) := fun w =>
      ih _ _ (by rw [Finset.card_erase_of_mem w.2, hs]; rfl)
    exact Finite.of_equiv _ (trailEquiv E s v).symm

theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  refine ⟨fun s hs v => ?_, by rw [Finset.card_powerset]⟩
  have hfin : ∀ (s : Finset (V × V)) (v : V), Finite (Trail E s v) :=
    fun s v => trail_finite E _ s v rfl
  refine ⟨hfin s v, ?_⟩
  haveI : ∀ w : Outgoing s v, Finite (Trail E (s.erase (v, w.val)) w.val) := fun w => hfin _ _
  have hcard : Nat.card (Trail E s v) = Nat.card (PLift (∀ w, (v, w) ∉ E)) +
      ∑ w : Outgoing s v, Nat.card (Trail E (s.erase (v, w.val)) w.val) := by
    rw [Nat.card_congr (trailEquiv E s v), Nat.card_sum, Nat.card_sigma]
  split_ifs with hsink
  · have : IsEmpty (Outgoing s v) := ⟨fun w => hsink w.val (hs w.2)⟩
    rw [hcard]
    haveI : Unique (PLift (∀ w, (v, w) ∉ E)) := ⟨⟨⟨hsink⟩⟩, fun _ => rfl⟩
    simp
  · have : IsEmpty (PLift (∀ w, (v, w) ∉ E)) := ⟨fun h => hsink h.down⟩
    rw [hcard]
    simp
