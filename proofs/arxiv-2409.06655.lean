import OMAStatements.S_arxiv_2409_06655
import Mathlib

open OMA.S_arxiv_2409_06655

lemma oma_pairSum_append (l m : List (ℤ × ℤ)) :
    pairSum (l ++ m) = pairSum l + pairSum m + (l.map fun a => (m.map (bracket a)).sum).sum := by
  induction l with
  | nil => simp [pairSum]
  | cons a l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]
    ring

lemma oma_bracket_add (a x y : ℤ × ℤ) : bracket a (x + y) = bracket a x + bracket a y := by
  simp [bracket]; ring

lemma oma_sum_bracket_add (r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    (r.map (bracket (x + y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
  induction r with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, ih, bracket, Prod.fst_add, Prod.snd_add]
    ring

lemma oma_score_append (k : ℤ) (l m : List (ℤ × ℤ)) :
    score k (l ++ m) = k - (l.map Prod.snd).sum - (m.map Prod.snd).sum + pairSum l + pairSum m
      + (l.map fun a => (m.map (bracket a)).sum).sum := by
  unfold score
  rw [oma_pairSum_append]
  simp only [List.map_append, List.sum_append]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hy3
  have hm1 : ∀ a : ℤ × ℤ, ((((x + y) :: r).map (bracket a)).sum) = (((x :: y :: r).map (bracket a)).sum) := by
    intro a
    simp only [List.map_cons, List.sum_cons, oma_bracket_add]
    ring
  have hm2 : ∀ a : ℤ × ℤ, (((y :: x :: r).map (bracket a)).sum) = (((x :: y :: r).map (bracket a)).sum) := by
    intro a
    simp only [List.map_cons, List.sum_cons]
    ring
  have hC1 : (l.map fun a => ((((x + y) :: r)).map (bracket a)).sum).sum
      = (l.map fun a => (((x :: y :: r)).map (bracket a)).sum).sum := by
    congr 1
    exact List.map_congr_left (fun a _ => hm1 a)
  have hC2 : (l.map fun a => (((y :: x :: r)).map (bracket a)).sum).sum
      = (l.map fun a => (((x :: y :: r)).map (bracket a)).sum).sum := by
    congr 1
    exact List.map_congr_left (fun a _ => hm2 a)
  have hb : 0 < bracket x y := by
    unfold bracket
    rcases lt_or_eq_of_le hy1 with h | h
    · nlinarith [mul_nonneg hx1.le hy2, mul_pos hx2 (neg_pos.mpr h)]
    · have := hy3 (by omega)
      nlinarith [mul_pos hx1 this, mul_nonneg hx2.le (le_of_eq h.symm)]
  refine ⟨?_, bracket x y, hb, ?_⟩
  · rw [oma_score_append, oma_score_append, hC1]
    simp only [pairSum, List.map_cons, List.sum_cons, oma_sum_bracket_add, Prod.snd_add]
    ring
  · rw [oma_score_append, oma_score_append, hC2]
    simp only [pairSum, List.map_cons, List.sum_cons]
    unfold bracket
    ring
