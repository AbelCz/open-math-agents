import OMAStatements.S_arxiv_2412_09797
import Mathlib

-- Credit: @AbelCz
open OMA.S_arxiv_2412_09797

theorem eval_append {G : Type} [Monoid G] (σ : ℕ → G) (a b : List ℕ) :
    eval σ (a ++ b) = eval σ a * eval σ b := by
  simp [eval, List.prod_append]

theorem eval_cons {G : Type} [Monoid G] (σ : ℕ → G) (a : ℕ) (b : List ℕ) :
    eval σ (a :: b) = σ a * eval σ b := by
  simp [eval]

theorem eval_nil {G : Type} [Monoid G] (σ : ℕ → G) : eval σ [] = 1 := by
  simp [eval]

theorem comm_eval {G : Type} [Monoid G] (σ : ℕ → G) (g : G) (l : List ℕ)
    (h : ∀ r ∈ l, σ r * g = g * σ r) : eval σ l * g = g * eval σ l := by
  induction l with
  | nil => simp [eval_nil]
  | cons a t ih =>
    rw [eval_cons, mul_assoc, ih (fun r hr => h r (List.mem_cons_of_mem _ hr)), ← mul_assoc,
      h a (List.mem_cons_self), mul_assoc]

theorem move_left {G : Type} [Monoid G] (σ : ℕ → G) (l : List ℕ) (x : ℕ)
    (h : ∀ r ∈ l, σ r * σ x = σ x * σ r) : eval σ (l ++ [x]) = eval σ (x :: l) := by
  have h1 : eval σ [x] = σ x := by simp [eval]
  rw [eval_append, eval_cons σ x l, h1, comm_eval σ (σ x) l h]

theorem chain_swap {G : Type} [Monoid G] (σ : ℕ → G) (n : ℕ)
    (hcomm : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → σ i * σ j = σ j * σ i)
    (hbraid : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n → σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1))
    (y k : ℕ) (hy : 1 ≤ y) (hi : y + 2 + k ≤ 2 * n) :
    eval σ (List.range' 1 (y + 2 + k) ++ [y + 1]) = eval σ ((y + 2) :: List.range' 1 (y + 2 + k)) := by
  have hsplit : List.range' 1 (y + 2 + k) =
      List.range' 1 y ++ (y + 1) :: (y + 2) :: List.range' (y + 3) k := by
    have e1 := List.range'_append (s := 1) (m := y) (n := 2 + k) (step := 1)
    rw [show y + 2 + k = y + (2 + k) by omega, ← e1, one_mul, show 2 + k = (k + 1) + 1 by omega,
      List.range'_succ, List.range'_succ]
    rw [show 1 + y = y + 1 by omega, show y + 1 + 1 = y + 2 by omega, show y + 2 + 1 = y + 3 by omega]
  rw [hsplit]
  have hP : ∀ r ∈ List.range' 1 y, σ r * σ (y + 2) = σ (y + 2) * σ r := by
    intro r hr
    rw [List.mem_range'_1] at hr
    exact hcomm r (y + 2) hr.1 (by omega) (by omega)
  have hPa : ∀ r ∈ List.range' 1 y, True := fun _ _ => trivial
  have hR : ∀ r ∈ List.range' (y + 3) k, σ r * σ (y + 1) = σ (y + 1) * σ r := by
    intro r hr
    rw [List.mem_range'_1] at hr
    exact (hcomm (y + 1) r (by omega) (by omega) (by omega)).symm
  have hbr := hbraid (y + 1) (by omega) (by omega)
  have hPb := comm_eval σ (σ (y + 2)) _ hP
  have hRa := comm_eval σ (σ (y + 1)) _ hR
  simp only [eval_append, eval_cons, eval_nil, List.append_assoc, mul_one] at *
  have hbr' : σ (y + 1) * σ (y + 2) * σ (y + 1) = σ (y + 2) * σ (y + 1) * σ (y + 2) := hbr
  generalize eval σ (List.range' 1 y) = P at *
  generalize eval σ (List.range' (y + 3) k) = R at *
  generalize σ (y + 1) = a at *
  generalize σ (y + 2) = b at *
  calc P * (a * (b * R) * a) = P * (a * b * (R * a)) := by simp [mul_assoc]
    _ = P * (a * b * (a * R)) := by rw [hRa]
    _ = P * ((a * b * a) * R) := by simp [mul_assoc]
    _ = P * ((b * a * b) * R) := by rw [hbr']
    _ = (P * b) * (a * b * R) := by simp [mul_assoc]
    _ = (b * P) * (a * b * R) := by rw [hPb]
    _ = b * (P * (a * (b * R))) := by simp [mul_assoc]

theorem shift_eval {G : Type} [Monoid G] (σ : ℕ → G) (pre R rest : List ℕ) (x z : ℕ)
    (h : eval σ (R ++ [z]) = eval σ (x :: R)) :
    eval σ (pre ++ [x] ++ R ++ rest) = eval σ (pre ++ R ++ z :: rest) := by
  have h1 : eval σ R * σ z = σ x * eval σ R := by
    simpa [eval_append, eval_cons, eval_nil] using h
  simp only [eval_append, eval_cons, eval_nil, mul_one]
  calc _ = eval σ pre * (σ x * eval σ R) * eval σ rest := by simp [mul_assoc]
    _ = eval σ pre * (eval σ R * σ z) * eval σ rest := by rw [h1]
    _ = _ := by simp [mul_assoc]

theorem inv_main {G : Type} [Monoid G] (σ : ℕ → G) (n : ℕ)
    (hcomm : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → σ i * σ j = σ j * σ i)
    (hbraid : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n → σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1))
    (rest : List ℕ) : ∀ (pre : List ℕ) (i : ℕ), 1 ≤ i → i ≤ 2 * n →
    (∀ x ∈ pre, 1 < x ∧ x ≤ 2 * n) → (∀ x ∈ rest, 1 < x ∧ x ≤ 2 * n) →
    ∃ w, (∀ a ∈ w, 1 ≤ a ∧ a ≤ 2 * n) ∧ w.length = (pre ++ List.range' 1 i ++ rest).length ∧
      eval σ w = eval σ (pre ++ List.range' 1 i ++ rest) ∧ outcome n w := by
  induction rest with
  | nil =>
    intro pre i hi1 hi2 hpre _
    refine ⟨pre ++ List.range' 1 i, ?_, by simp, by simp, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact ⟨(hpre a h).1.le, (hpre a h).2⟩
      · rw [List.mem_range'_1] at h
        exact ⟨h.1, by omega⟩
    · by_cases hp : pre = []
      · subst hp
        exact Or.inl ⟨i, hi1, hi2, by simp⟩
      · refine Or.inr (Or.inr ⟨pre, List.range' 2 (i - 1), ?_, hp, ?_, ?_⟩)
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp [List.range'_succ]
        · intro h; have := hpre 1 h; omega
        · intro h; rw [List.mem_range'_1] at h; omega
  | cons x rest ih =>
    intro pre i hi1 hi2 hpre hrest
    have hx := hrest x (List.mem_cons_self)
    have hrest' : ∀ y ∈ rest, 1 < y ∧ y ≤ 2 * n := fun y hy => hrest y (List.mem_cons_of_mem _ hy)
    rcases lt_trichotomy x i with hlt | heq | hgt
    · -- 2 ≤ x < i
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ k, i = y + 2 + k := ⟨i - (y + 2), by omega⟩
      obtain ⟨w, hw1, hw2, hw3, hw4⟩ := ih (pre ++ [y + 2]) (y + 2 + k) hi1 hi2
        (by
          intro a ha
          rcases List.mem_append.1 ha with h | h
          · exact hpre a h
          · simp at h; subst h; omega) hrest'
      refine ⟨w, hw1, ?_, ?_, hw4⟩
      · rw [hw2]; simp; omega
      · rw [hw3]
        exact shift_eval σ pre _ rest (y + 2) (y + 1) (chain_swap σ n hcomm hbraid y k (by omega) hi2)
    · subst heq
      have hw : pre ++ List.range' 1 (x - 1) ++ x :: x :: rest = pre ++ List.range' 1 x ++ x :: rest := by
        obtain ⟨j, rfl⟩ : ∃ j, x = j + 1 := ⟨x - 1, by omega⟩
        simp [List.range'_concat]; omega
      refine ⟨pre ++ List.range' 1 (x - 1) ++ x :: x :: rest, ?_, ?_, ?_, ?_⟩
      · intro a ha
        simp only [List.mem_append, List.mem_cons, List.mem_range'_1] at ha
        rcases ha with (h | h) | h | h | h
        · exact ⟨(hpre a h).1.le, (hpre a h).2⟩
        · omega
        · omega
        · omega
        · exact ⟨(hrest' a h).1.le, (hrest' a h).2⟩
      · rw [hw]
      · rw [hw]
      · exact Or.inr (Or.inl ⟨pre ++ List.range' 1 (x - 1), rest, x, hx.1, hx.2, by simp⟩)
    · by_cases hx1 : x = i + 1
      · subst hx1
        have hl : pre ++ List.range' 1 (i + 1) ++ rest = pre ++ List.range' 1 i ++ (i + 1) :: rest := by
          simp [List.range'_concat]; omega
        obtain ⟨w, hw1, hw2, hw3, hw4⟩ := ih pre (i + 1) (by omega) hx.2 hpre hrest'
        refine ⟨w, hw1, ?_, ?_, hw4⟩
        · rw [hw2, hl]
        · rw [hw3, hl]
      · obtain ⟨w, hw1, hw2, hw3, hw4⟩ := ih (pre ++ [x]) i hi1 hi2
          (by
            intro a ha
            rcases List.mem_append.1 ha with h | h
            · exact hpre a h
            · simp at h; subst h; exact hx) hrest'
        refine ⟨w, hw1, ?_, ?_, hw4⟩
        · rw [hw2]; simp; omega
        · rw [hw3]
          apply shift_eval σ pre _ rest x x
          apply move_left
          intro r hr
          rw [List.mem_range'_1] at hr
          exact hcomm r x (by omega) hx.2 (by omega)

theorem part1 {G : Type} [Monoid G] (σ : ℕ → G) (n : ℕ)
    (hc : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → σ i * σ j = σ j * σ i)
    (hb : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n → σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1))
    (h2n : 1 ≤ 2 * n) (tail : List ℕ) (ht : ∀ i ∈ tail, 1 < i ∧ i ≤ 2 * n) :
    ∃ w, (∀ i ∈ w, 1 ≤ i ∧ i ≤ 2 * n) ∧ w.length = tail.length + 1 ∧
      eval σ w = eval σ (1 :: tail) ∧ outcome n w := by
  obtain ⟨w, h1, h2, h3, h4⟩ := inv_main σ n hc hb tail [] 1 le_rfl h2n (by simp) ht
  refine ⟨w, h1, ?_, ?_, h4⟩
  · rw [h2]; simp
  · rw [h3]; simp

theorem eval_op {G : Type} [Monoid G] (σ : ℕ → G) (w : List ℕ) :
    eval (fun i => MulOpposite.op (σ i)) w = MulOpposite.op (eval σ w.reverse) := by
  induction w with
  | nil => simp [eval_nil]
  | cons a t ih =>
    rw [eval_cons, ih, List.reverse_cons, eval_append, ← MulOpposite.op_mul]
    simp [eval]

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_09797.main := by
  intro G _ n σ hc hb h2n tail ht
  refine ⟨part1 σ n hc hb h2n tail ht, ?_⟩
  have hc' : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j →
      (fun i => MulOpposite.op (σ i)) i * (fun i => MulOpposite.op (σ i)) j =
        (fun i => MulOpposite.op (σ i)) j * (fun i => MulOpposite.op (σ i)) i := by
    intro i j h1 h2 h3
    simp only [← MulOpposite.op_mul]
    rw [hc i j h1 h2 h3]
  have hb' : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n →
      (fun i => MulOpposite.op (σ i)) i * (fun i => MulOpposite.op (σ i)) (i + 1) *
        (fun i => MulOpposite.op (σ i)) i =
        (fun i => MulOpposite.op (σ i)) (i + 1) * (fun i => MulOpposite.op (σ i)) i *
          (fun i => MulOpposite.op (σ i)) (i + 1) := by
    intro i h1 h2
    simp only [← MulOpposite.op_mul]
    rw [← mul_assoc, ← mul_assoc, hb i h1 h2]
  obtain ⟨w', h1, h2, h3, h4⟩ := part1 (G := Gᵐᵒᵖ) (fun i => MulOpposite.op (σ i)) n hc' hb' h2n tail.reverse
    (by intro i hi; exact ht i (List.mem_reverse.1 hi))
  refine ⟨w'.reverse, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact h1 i (List.mem_reverse.1 hi)
  · simp [h2]
  · rw [eval_op, eval_op] at h3
    have := MulOpposite.op_injective h3
    simpa using this
  · simpa using h4
