import OMAStatements.S_mo_335008
import Mathlib

open OMA.S_mo_335008 in
theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  let st : Index → Set Bool := fun i => if (ofLex i).1 = 0 then {false} else Set.univ
  have hmono : Monotone st := by
    intro i j hij x hx
    simp only [st] at hx ⊢
    by_cases hj : (ofLex j).1 = 0
    · have hi : (ofLex i).1 = 0 := by
        have h := Prod.Lex.le_iff.1 hij
        rcases h with h | h
        · rw [hj] at h; exact absurd h (Fin.not_lt_zero _)
        · rw [h.1, hj]
      rw [if_pos hi] at hx
      rw [if_pos hj]
      exact hx
    · rw [if_neg hj]; trivial
  obtain ⟨D, hD⟩ : ∃ D : Diagram, D.stage = st :=
    ⟨{ stage := st
       pointed := fun i => by
         simp only [st]; split_ifs
         · rfl
         · trivial
       inclusion := hmono
       factorsAtSuccessor := fun i x hx => by
         have e : (ofLex (next i)).1 = (ofLex i).1 := rfl
         simp only [st] at hx ⊢
         rw [e] at hx
         exact hx }, rfl⟩
  refine ⟨D, ?_⟩
  intro hsurj
  let val : Quot (Transition D) → Bool :=
    Quot.lift (fun v : Vertex D => v.2.val) (fun a b h => h.2)
  have hone : (ofLex (toLex ((1 : Fin 2), (0 : ℕ)) : Index)).1 ≠ 0 := by simp
  have hmem : true ∈ D.stage (toLex ((1 : Fin 2), (0 : ℕ))) := by
    rw [hD]
    simp only [st]
    rw [if_neg hone]
    trivial
  obtain ⟨x, hx⟩ := hsurj (Quot.mk _ ⟨toLex ((1 : Fin 2), (0 : ℕ)), ⟨true, hmem⟩⟩)
  have h1 := congrArg val hx
  have hxv : x.val = false := by
    have h0 : ∀ b : Bool, b ∈ D.stage first → b = false := by
      intro b hb
      rw [hD] at hb
      simpa [st, first] using hb
    exact h0 _ x.2
  have h2 : val (componentAtFirst D x) = x.val := rfl
  have h3 : val (Quot.mk _ ⟨toLex ((1 : Fin 2), (0 : ℕ)), ⟨true, hmem⟩⟩) = true := rfl
  rw [h2, h3, hxv] at h1
  exact Bool.false_ne_true h1
