import OMAStatements.S_arxiv_2409_06655

open OMA.S_arxiv_2409_06655

theorem OMA.h1 (x y : ℤ × ℤ) (l r : List (ℤ × ℤ)) :
    pairSum (l ++ (x + y) :: r) = pairSum (l ++ x :: y :: r) - bracket x y := by
  induction l with
  | nil =>
    have h : ∀ r : List (ℤ × ℤ), (r.map (bracket (x + y))).sum
        = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
      intro r
      induction r with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.sum_cons, ih, bracket, Prod.fst_add, Prod.snd_add]; ring
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons, h]
    ring
  | cons a l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, ih, bracket, Prod.fst_add, Prod.snd_add]
    ring

theorem OMA.h2 (x y : ℤ × ℤ) (l r : List (ℤ × ℤ)) :
    pairSum (l ++ y :: x :: r) = pairSum (l ++ x :: y :: r) - 2 * bracket x y := by
  induction l with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons, bracket]
    ring
  | cons a l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, ih, bracket]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hy
  refine ⟨?_, bracket x y, ?_, ?_⟩
  · rw [score, score, OMA.h1]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      Prod.snd_add]
    ring
  · simp only [bracket]
    rcases hy1.lt_or_eq with h | h
    · nlinarith [mul_nonneg hx1.le hy2, mul_pos hx2 (neg_pos.mpr h)]
    · have := hy h.ge
      rw [h]; nlinarith [mul_pos hx1 this]
  · rw [score, score, OMA.h2]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
