import OMAStatements.S_arxiv_2003_13651

open OMA.S_arxiv_2003_13651 in
theorem OMA.aux {W D C : Type*} {S : ℕ → Type*} (M : Model W D C S) (p : Formula C S) :
    ∀ (w : W) (g h : ℕ → M.dom w), (∀ x ∈ p.free, g x = h x) →
      (M.holds p w g ↔ M.holds p w h) := by
  induction p with
  | truth => intro w g h _; simp only [Model.holds]
  | atom r ts =>
    intro w g h hgh
    simp only [Model.holds]
    have : (fun i => (ts i).elim g (M.const w)) = (fun i => (ts i).elim h (M.const w)) := by
      funext i
      cases hi : ts i with
      | inl x => exact hgh x ⟨i, hi⟩
      | inr c => rfl
    rw [this]
  | conj p q ihp ihq =>
    intro w g h hgh
    simp only [Model.holds]
    rw [ihp w g h (fun x hx => hgh x (Or.inl hx)), ihq w g h (fun x hx => hgh x (Or.inr hx))]
  | diamond p ih =>
    intro w g h hgh
    simp only [Model.holds]
    apply exists_congr; intro v
    apply exists_congr; intro hacc
    apply ih
    intro x hx
    apply Subtype.ext
    show (g x : D) = (h x : D)
    rw [hgh x hx]
  | all x p ih =>
    intro w g h hgh
    simp only [Model.holds]
    apply forall_congr'; intro d
    apply ih
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
      exact hgh y ⟨hy, hyx⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main := by
  intro W D C S M w g h Γ p hgh hdisj
  apply OMA.aux
  intro x hx
  exact hgh x (fun hΓ => Set.disjoint_left.mp hdisj hx hΓ)
