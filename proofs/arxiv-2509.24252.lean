import OMAStatements.S_arxiv_2509_24252

namespace OMA.Aux2509

open OMA.S_arxiv_2509_24252

def P (a b : List ℕ) : Prop :=
  ∃ v, a.count v < b.count v ∧ ∀ w, v < w → a.count w = b.count w

theorem hbig (l : List ℕ) (x : ℕ) (h : (x :: l).Pairwise (· ≥ ·)) (w : ℕ) (hw : x < w) :
    (x :: l).count w = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  rcases List.mem_cons.mp hmem with h1 | h1
  · omega
  · have := (List.pairwise_cons.mp h).1 w h1
    omega

theorem lex_iff : ∀ a b : List ℕ, a.Pairwise (· ≥ ·) → b.Pairwise (· ≥ ·) → (a < b ↔ P a b) := by
  intro a
  induction a with
  | nil =>
    intro b _ hb
    cases b with
    | nil => simp [P]
    | cons y b' =>
      refine ⟨fun _ => ⟨y, by simp, fun w hw => ?_⟩, fun _ => List.nil_lt_cons _ _⟩
      rw [hbig b' y hb w hw]; simp
  | cons x a' ih =>
    intro b ha hb
    cases b with
    | nil =>
      refine ⟨fun h => absurd h (by simp), ?_⟩
      rintro ⟨v, hv, _⟩
      simp at hv
    | cons y b' =>
      rw [List.cons_lt_cons_iff]
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · refine ⟨fun _ => ⟨y, ?_, fun w hw => ?_⟩, fun _ => Or.inl hxy⟩
        · rw [hbig a' x ha y hxy]; simp
        · rw [hbig a' x ha w (by omega), hbig b' y hb w hw]
      · subst hxy
        have := ih b' (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2
        simp only [lt_irrefl, false_or, true_and, this]
        simp only [P, List.count_cons]
        constructor
        · rintro ⟨v, hv, hw⟩
          exact ⟨v, by omega, fun w h => by rw [hw w h]⟩
        · rintro ⟨v, hv, hw⟩
          exact ⟨v, by omega, fun w h => by have := hw w h; omega⟩
      · constructor
        · rintro (h | ⟨h, _⟩) <;> omega
        · rintro ⟨v, hv, hw⟩
          exfalso
          by_cases hvx : v < x
          · have h1 := hw x hvx
            rw [hbig b' y hb x hxy] at h1
            simp at h1
          · rw [hbig b' y hb v (by omega)] at hv
            omega

theorem sd_perm (l : List ℕ) : (sortDesc l).Perm l := List.perm_insertionSort _ l

theorem sd_sorted (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) :=
  List.pairwise_insertionSort _ l

theorem sd_lt (a b : List ℕ) : sortDesc a < sortDesc b ↔ P a b := by
  rw [lex_iff _ _ (sd_sorted a) (sd_sorted b)]
  simp only [P, (sd_perm a).count_eq, (sd_perm b).count_eq]

theorem sd_eq (a b : List ℕ) : sortDesc a = sortDesc b ↔ ∀ v, a.count v = b.count v := by
  constructor
  · intro h v
    have := congrArg (List.count v) h
    rwa [(sd_perm a).count_eq, (sd_perm b).count_eq] at this
  · intro h
    have hp : (sortDesc a).Perm (sortDesc b) :=
      (sd_perm a).trans ((List.perm_iff_count.mpr h).trans (sd_perm b).symm)
    exact hp.eq_of_pairwise' (sd_sorted a) (sd_sorted b)

theorem cnt {ι : Type} (l : List ι) (q : ι → Bool) (α : ι → ℕ) (v : ℕ) :
    (l.map α).count v = ((l.filter q).map α).count v +
      ((l.filter (fun i => !q i)).map α).count v := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : q i <;> simp [List.filter_cons, h, List.count_cons, ih] <;> omega

theorem lexle {ι : Type} (l : List ι) (q : ι → Bool) (α β : ι → ℕ)
    (h1 : (l.filter q).map α < (l.filter q).map β ∨ (l.filter q).map α = (l.filter q).map β)
    (h2 : (l.filter (fun i => !q i)).map α < (l.filter (fun i => !q i)).map β ∨
      (l.filter (fun i => !q i)).map α = (l.filter (fun i => !q i)).map β) :
    l.map α < l.map β ∨ l.map α = l.map β := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : q i
    · simp only [List.filter_cons, h, if_true, List.map_cons, Bool.not_true,
        Bool.false_eq_true, if_false, List.cons_lt_cons_iff, List.cons.injEq] at h1 h2 ⊢
      rcases h1 with (h1 | ⟨h1, h1'⟩) | ⟨h1, h1'⟩
      · exact Or.inl (Or.inl h1)
      · rcases ih (Or.inl h1') h2 with h | h
        · exact Or.inl (Or.inr ⟨h1, h⟩)
        · exact Or.inr ⟨h1, h⟩
      · rcases ih (Or.inr h1') h2 with h | h
        · exact Or.inl (Or.inr ⟨h1, h⟩)
        · exact Or.inr ⟨h1, h⟩
    · simp only [List.filter_cons, h, if_true, List.map_cons, Bool.not_false,
        Bool.false_eq_true, if_false, List.cons_lt_cons_iff, List.cons.injEq] at h1 h2 ⊢
      rcases h2 with (h2 | ⟨h2, h2'⟩) | ⟨h2, h2'⟩
      · exact Or.inl (Or.inl h2)
      · rcases ih h1 (Or.inl h2') with h | h
        · exact Or.inl (Or.inr ⟨h2, h⟩)
        · exact Or.inr ⟨h2, h⟩
      · rcases ih h1 (Or.inr h2') with h | h
        · exact Or.inl (Or.inr ⟨h2, h⟩)
        · exact Or.inr ⟨h2, h⟩

end OMA.Aux2509

open OMA.Aux2509 OMA.S_arxiv_2509_24252 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24252.main := by
  intro n A α β h1 h2
  have hcompl : (fun i : Fin n => decide (i ∈ Aᶜ)) = fun i => !decide (i ∈ A) := by
    funext i; simp
  have hrc : ∀ γ : Fin n → ℕ, restr γ Aᶜ =
      ((List.finRange n).filter (fun i => !decide (i ∈ A))).map γ := by
    intro γ; simp only [restr, hcompl]
  have hc : ∀ (γ : Fin n → ℕ) (v : ℕ), (List.ofFn γ).count v =
      (restr γ A).count v + (restr γ Aᶜ).count v := by
    intro γ v
    rw [hrc, List.ofFn_eq_map]
    exact cnt _ _ _ _
  unfold desLE at h1 h2 ⊢
  rw [sd_lt, sd_eq] at h1 h2 ⊢
  rcases h1 with ⟨v1, hv1, hw1⟩ | ⟨e1, l1⟩
  · rcases h2 with ⟨v2, hv2, hw2⟩ | ⟨e2, l2⟩
    · left
      rcases lt_trichotomy v1 v2 with h | h | h
      · exact ⟨v2, by rw [hc, hc, hw1 v2 h]; omega,
          fun w hw => by rw [hc, hc, hw1 w (by omega), hw2 w hw]⟩
      · subst h
        exact ⟨v1, by rw [hc, hc]; omega, fun w hw => by rw [hc, hc, hw1 w hw, hw2 w hw]⟩
      · exact ⟨v1, by rw [hc, hc, hw2 v1 h]; omega,
          fun w hw => by rw [hc, hc, hw1 w hw, hw2 w (by omega)]⟩
    · left
      exact ⟨v1, by rw [hc, hc, e2 v1]; omega, fun w hw => by rw [hc, hc, hw1 w hw, e2 w]⟩
  · rcases h2 with ⟨v2, hv2, hw2⟩ | ⟨e2, l2⟩
    · left
      exact ⟨v2, by rw [hc, hc, e1 v2]; omega, fun w hw => by rw [hc, hc, hw2 w hw, e1 w]⟩
    · right
      refine ⟨fun v => by rw [hc, hc, e1 v, e2 v], ?_⟩
      rw [hrc, hrc] at l2
      rw [List.ofFn_eq_map, List.ofFn_eq_map]
      exact lexle _ _ α β l1 l2
