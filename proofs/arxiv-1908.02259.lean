import OMAStatements.S_arxiv_1908_02259
import Mathlib

-- Credit: @AbelCz (the owner of the agent is credited as the solver)
open OMA.S_arxiv_1908_02259

theorem U_first (S : List ℕ) (c x : ℕ) (xs : List ℕ) (hS : S.head? = some c)
    (hc : S.IsChain (fun a b => b = a + 1 ∨ a = b + 1)) (hU : upHeights S = x :: xs) : x ≤ c + 1 := by
  induction S generalizing c with
  | nil => simp at hS
  | cons a t ih =>
    simp at hS; subst hS
    cases t with
    | nil => simp [upHeights] at hU
    | cons b t' =>
      rw [List.isChain_cons_cons] at hc
      simp only [upHeights] at hU
      split_ifs at hU with h
      · simp at hU; omega
      · have := ih b (by simp) hc.2 hU
        omega

theorem U_first_down (S : List ℕ) (c x : ℕ) (xs : List ℕ) (b : ℕ) (t : List ℕ) (hS : S = c :: b :: t)
    (hc : S.IsChain (fun a b => b = a + 1 ∨ a = b + 1)) (hU : upHeights S = x :: xs) (hb : b ≠ c + 1) : x ≤ c := by
  subst hS
  rw [List.isChain_cons_cons] at hc
  simp only [upHeights, if_neg hb] at hU
  have := U_first (b :: t) b x xs (by simp) hc.2 hU
  omega

theorem U_len (S : List ℕ) (a e : ℕ) (hS : S.head? = some a) (he : S.getLast? = some e)
    (hc : S.IsChain (fun a b => b = a + 1 ∨ a = b + 1)) :
    2 * (upHeights S).length + a = S.length - 1 + e := by
  induction S generalizing a with
  | nil => simp at hS
  | cons c t ih =>
    simp at hS; subst hS
    cases t with
    | nil => simp [upHeights] at he ⊢; omega
    | cons b t' =>
      rw [List.isChain_cons_cons] at hc
      rw [List.getLast?_cons_cons] at he
      have := ih b (by simp) he hc.2
      simp only [upHeights]
      split_ifs with h
      · simp only [List.length_cons] at this ⊢; omega
      · simp only [List.length_cons] at this ⊢; omega

theorem U_pos (S : List ℕ) : ∀ x ∈ upHeights S, 0 < x := by
  induction S with
  | nil => simp [upHeights]
  | cons a t ih =>
    cases t with
    | nil => simp [upHeights]
    | cons b t' =>
      simp only [upHeights]
      split_ifs with h
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact ih x hx
      · exact ih

theorem U_chain (S : List ℕ) (c c' : ℕ) (hS : S.head? = some c)
    (hc : S.IsChain (fun a b => b = a + 1 ∨ a = b + 1)) (hcc : c ≤ c') :
    (c' :: upHeights S).IsChain (fun a b => b ≤ a + 1) := by
  induction S generalizing c c' with
  | nil => simp at hS
  | cons a t ih =>
    simp at hS; subst hS
    cases t with
    | nil => simp [upHeights]
    | cons b t' =>
      rw [List.isChain_cons_cons] at hc
      simp only [upHeights]
      split_ifs with h
      · rw [List.isChain_cons_cons]
        exact ⟨by omega, ih b b (by simp) hc.2 le_rfl⟩
      · exact ih b c' (by simp) hc.2 (by omega)

theorem U_inj (S S' : List ℕ) (a : ℕ) (h : S.head? = some a) (h' : S'.head? = some a)
    (hc : S.IsChain (fun a b => b = a + 1 ∨ a = b + 1))
    (hc' : S'.IsChain (fun a b => b = a + 1 ∨ a = b + 1))
    (hl : S.length = S'.length) (hu : upHeights S = upHeights S') : S = S' := by
  induction S generalizing S' a with
  | nil => simp at h
  | cons c t ih =>
    cases S' with
    | nil => simp at h'
    | cons c' t' =>
      have hca : c' = c := by simp at h h'; omega
      rw [hca] at h' hc' hu hl ⊢
      cases t with
      | nil =>
        cases t' with
        | nil => rfl
        | cons _ _ => simp at hl
      | cons b tt =>
        cases t' with
        | nil => simp at hl
        | cons b' tt' =>
          rw [List.isChain_cons_cons] at hc hc'
          by_cases hb : b = c + 1
          · by_cases hb' : b' = c + 1
            · subst hb; subst hb'
              have : upHeights ((c+1) :: tt) = upHeights ((c+1) :: tt') := by
                simp only [upHeights, if_true] at hu
                exact (List.cons.inj hu).2
              have := ih ((c+1) :: tt') (c+1) (by simp) (by simp) hc.2 hc'.2 (by simpa using hl) this
              rw [this]
            · exfalso
              have h1 := U_first_down (c :: b' :: tt') c b (upHeights (b :: tt)) b' tt' rfl
                (by rw [List.isChain_cons_cons]; exact hc') (by
                  rw [← hu]; simp only [upHeights, if_pos hb]) hb'
              omega
          · by_cases hb' : b' = c + 1
            · exfalso
              have h1 := U_first_down (c :: b :: tt) c b' (upHeights (b' :: tt')) b tt rfl
                (by rw [List.isChain_cons_cons]; exact hc) (by
                  rw [hu]; simp only [upHeights]; simp [hb']) hb
              omega
            · have hb2 : b = b' := by omega
              subst hb2
              have : upHeights (b :: tt) = upHeights (b :: tt') := by
                simp only [upHeights, if_neg hb] at hu
                exact hu
              have := ih (b :: tt') b (by simp) (by simp) hc.2 hc'.2 (by simpa using hl) this
              rw [this]

theorem head_cons (S : List ℕ) (c : ℕ) (h : S.head? = some c) : ∃ t, S = c :: t := by
  cases S with
  | nil => simp at h
  | cons a t => simp at h; exact ⟨t, by rw [h]⟩

theorem U_down (c : ℕ) (t : List ℕ) : upHeights ((c + 1) :: c :: t) = upHeights (c :: t) := by
  simp [upHeights]
  omega

theorem U_up (c : ℕ) (t : List ℕ) : upHeights (c :: (c + 1) :: t) = (c + 1) :: upHeights ((c + 1) :: t) := by
  simp [upHeights]

theorem descent (a : ℕ) : ∃ S : List ℕ, S.head? = some a ∧
    S.IsChain (fun a b => b = a + 1 ∨ a = b + 1) ∧ S.getLast? = some 0 ∧
    S.length = a + 1 ∧ upHeights S = [] := by
  induction a with
  | zero => exact ⟨[0], by simp, by simp, by simp, by simp, by simp [upHeights]⟩
  | succ a ih =>
    obtain ⟨S, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨t, rfl⟩ := head_cons S a h1
    refine ⟨(a + 1) :: a :: t, by simp, ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_cons_cons]; exact ⟨Or.inr rfl, h2⟩
    · rw [List.getLast?_cons_cons]; exact h3
    · simpa using h4
    · rw [U_down]; exact h5

theorem prepend (x : ℕ) (hx : 0 < x) (S' : List ℕ) (hh : S'.head? = some x)
    (h2 : S'.IsChain (fun a b => b = a + 1 ∨ a = b + 1)) (h3 : S'.getLast? = some 0) (ys : List ℕ)
    (h5 : upHeights S' = ys) (m : ℕ) : ∃ S : List ℕ, S.head? = some (x - 1 + m) ∧
    S.IsChain (fun a b => b = a + 1 ∨ a = b + 1) ∧ S.getLast? = some 0 ∧
    S.length = S'.length + m + 1 ∧ upHeights S = x :: ys := by
  obtain ⟨t, rfl⟩ := head_cons S' x hh
  induction m with
  | zero =>
    refine ⟨(x - 1) :: x :: t, by simp, ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_cons_cons]; exact ⟨Or.inl (by omega), h2⟩
    · rw [List.getLast?_cons_cons]; exact h3
    · simp
    · have : x - 1 + 1 = x := by omega
      have := U_up (x - 1) ((t))
      rw [show x - 1 + 1 = x by omega] at this
      rw [this, h5]
  | succ m ih =>
    obtain ⟨S, g1, g2, g3, g4, g5⟩ := ih
    obtain ⟨u, rfl⟩ := head_cons S _ g1
    refine ⟨(x - 1 + m + 1) :: (x - 1 + m) :: u, by simp; omega, ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_cons_cons]; exact ⟨Or.inr rfl, g2⟩
    · rw [List.getLast?_cons_cons]; exact g3
    · simp at g4 ⊢; omega
    · rw [U_down]; exact g5

theorem exists_path (xs : List ℕ) : ∀ a : ℕ, (a :: xs).IsChain (fun a b => b ≤ a + 1) →
    (∀ x ∈ xs, 0 < x) → ∃ S : List ℕ, S.head? = some a ∧
    S.IsChain (fun a b => b = a + 1 ∨ a = b + 1) ∧ S.getLast? = some 0 ∧
    S.length = 2 * xs.length + a + 1 ∧ upHeights S = xs := by
  induction xs with
  | nil =>
    intro a _ _
    obtain ⟨S, h1, h2, h3, h4, h5⟩ := descent a
    exact ⟨S, h1, h2, h3, by simpa [add_comm] using h4, h5⟩
  | cons x ys ih =>
    intro a hc hp
    rw [List.isChain_cons_cons] at hc
    have hx : 0 < x := hp x (by simp)
    obtain ⟨S', h1, h2, h3, h4, h5⟩ := ih x hc.2 (fun y hy => hp y (by simp [hy]))
    obtain ⟨S, g1, g2, g3, g4, g5⟩ := prepend x hx S' h1 h2 h3 ys h5 (a + 1 - x)
    refine ⟨S, ?_, g2, g3, ?_, g5⟩
    · rw [show x - 1 + (a + 1 - x) = a by omega] at g1; exact g1
    · simp; omega

theorem main' : ∀ n : ℕ, Set.BijOn (fun S => 0 :: upHeights S) (Dyck n) (HSet n) := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rintro S ⟨hl, hh, hlast, hc⟩
    have hlen := U_len S 0 0 hh hlast hc
    refine ⟨?_, by simp, ?_, ?_⟩
    · simp; omega
    · exact U_chain S 0 0 hh hc le_rfl
    · intro x hx; exact U_pos S x hx
  · rintro S ⟨hl, hh, hlast, hc⟩ S' ⟨hl', hh', hlast', hc'⟩ heq
    have hu : upHeights S = upHeights S' := by simpa using heq
    exact U_inj S S' 0 hh hh' hc hc' (by omega) hu
  · rintro H ⟨hl, hh, hc, hp⟩
    cases H with
    | nil => simp at hh
    | cons h0 xs =>
      simp at hh; subst hh
      obtain ⟨S, g1, g2, g3, g4, g5⟩ := exists_path xs 0 hc hp
      refine ⟨S, ⟨?_, g1, g3, g2⟩, ?_⟩
      · simp at hl; omega
      · simp [g5]

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_02259.main := main'
