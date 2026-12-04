import OMAStatements.S_arxiv_1904_04628

namespace Fab4AT
open OMA.S_arxiv_1904_04628

theorem prod_pos {S G : Type*} [Group G] (eval : FreeGroup S →* G) (Pos : G → Prop)
    (hmul : ∀ a b, Pos a → Pos b → Pos (a * b)) :
    ∀ word : List (FreeGroup S), word ≠ [] → (∀ w ∈ word, Pos (eval w)) →
      Pos (eval word.prod) := by
  intro word
  induction word with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _ hp
    by_cases hr : rest = []
    · subst hr
      simpa using hp a (List.mem_cons_self)
    · rw [List.prod_cons, map_mul]
      exact hmul _ _ (hp a (List.mem_cons_self))
        (ih hr (fun w hw => hp w (List.mem_cons_of_mem _ hw)))

theorem no_tree {S G : Type*} [Group G] (eval : FreeGroup S →* G) (Pos : G → Prop)
    (hmul : ∀ a b, Pos a → Pos b → Pos (a * b)) (h1 : ¬ Pos 1)
    (htot : ∀ g, g ≠ 1 → Pos g ∨ Pos g⁻¹) :
    ∀ path, NonorderingSubtree eval path → (∀ w ∈ path, Pos (eval w)) → False := by
  intro path h
  induction h with
  | leaf word nonempty onPath relation =>
    intro hp
    have := prod_pos eval Pos hmul word nonempty (fun w hw => hp w (onPath w hw))
    rw [relation] at this
    exact h1 this
  | branch w nontrivial left right ihl ihr =>
    intro hp
    rcases htot _ nontrivial with h | h
    · apply ihl
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact hp x hx
    · apply ihr
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [map_inv]; exact h
      · exact hp x hx

end Fab4AT

open Fab4AT OMA.S_arxiv_1904_04628 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628.main := by
  intro S G _ eval hex hord
  obtain ⟨w, hw, ht⟩ := hex
  obtain ⟨order, hmono⟩ := hord
  letI := order
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · refine no_tree eval (fun g => g < 1) ?_ (lt_irrefl _) ?_ [w] ht ?_
    · intro a b ha hb
      have := hmono a hb
      rw [mul_one] at this
      exact lt_trans this ha
    · intro g hg
      rcases lt_or_gt_of_ne hg with h | h
      · exact Or.inl h
      · right
        have := hmono g⁻¹ h
        rwa [mul_one, inv_mul_cancel] at this
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact hlt
  · refine no_tree eval (fun g => 1 < g) ?_ (lt_irrefl _) ?_ [w] ht ?_
    · intro a b ha hb
      have := hmono a hb
      rw [mul_one] at this
      exact lt_trans ha this
    · intro g hg
      rcases lt_or_gt_of_ne hg with h | h
      · right
        have := hmono g⁻¹ h
        rwa [mul_one, inv_mul_cancel] at this
      · exact Or.inl h
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact hgt
