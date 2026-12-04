import OMAStatements.S_arxiv_2602_06553

namespace Fab4AN
open OMA.S_arxiv_2602_06553

def Z : Term := ⟨.pureZ, zPower 3⟩
def X (p : ℕ) : Term := ⟨.pureBase, ⟨p, 0, 0, 0⟩⟩
def Y (q : ℕ) : Term := ⟨.pureBase, ⟨0, q, 0, 0⟩⟩
def S (p q bx bw : ℕ) : State := ⟨[Z, X p, Y q], ⟨bx, bw, 0, 0⟩⟩

theorem pm_x (p q : ℕ) : pureMaximum [Z, X p, Y q] .x = p := by
  simp [pureMaximum, Z, X, Y, zPower, setExponent, extract]

theorem pm_y (p q : ℕ) : pureMaximum [Z, X p, Y q] .y = q := by
  simp [pureMaximum, Z, X, Y, zPower, setExponent, extract]

theorem pm_w (p q : ℕ) : pureMaximum [Z, X p, Y q] .w = 0 := by
  simp [pureMaximum, Z, X, Y, zPower, setExponent, extract]

theorem order_S (p q bx bw : ℕ) : order (S p q bx bw) = 3 := by
  simp [order, S, Z, X, Y, pureZ, zPower, List.filter]

theorem center_x (p q bx bw : ℕ) (hq : q ≤ p) (hp : 0 < p) : center (S p q bx bw) = .x := by
  unfold center
  simp only [S, pm_x, pm_y, pm_w]
  simp [largestBase, hq, hp]

theorem center_y (p q bx bw : ℕ) (hq : p < q) : center (S p q bx bw) = .y := by
  unfold center
  simp only [S, pm_x, pm_y, pm_w]
  have : ¬ q ≤ p := by omega
  have h2 : 0 < q := by omega
  simp [largestBase, this, h2]

theorem stepx (p q bx bw : ℕ) (hq : q ≤ p) (hp : 3 < p) (hq0 : 0 < q) :
    step (S p q bx bw) = S (p - 3) q (bx + 3) 0 := by
  have hc := center_x p q bx bw hq (by omega)
  have ho := order_S p q bx bw
  unfold step
  simp only [hc, ho]
  have h1 : p - 3 ≠ 0 := by omega
  have h2 : q ≠ 0 := by omega
  simp [S, Z, X, Y, zPower, setExponent, extract, degree, h1, h2]

theorem stepy (p q bx bw : ℕ) (hq : p < q) (hq3 : 3 < q) (hp0 : 0 < p) :
    step (S p q bx bw) = S p (q - 3) 0 (bw + 3) := by
  have hc := center_y p q bx bw hq
  have ho := order_S p q bx bw
  unfold step
  simp only [hc, ho]
  have h1 : q - 3 ≠ 0 := by omega
  have h2 : p ≠ 0 := by omega
  simp [S, Z, X, Y, zPower, setExponent, extract, degree, h1, h2]

theorem mono_S (p q bx bw : ℕ) : monomialPhase (S p q bx bw) = false := by
  simp [monomialPhase, S, Z, zPower]

theorem lead_S (p q bx bw : ℕ) : leadingRank (S p q bx bw) = 3 + 1 / 4 := by
  unfold leadingRank
  rw [mono_S, order_S]
  norm_num

theorem min2 (a b : ℝ) : ([a, b].min?).getD 0 = min a b := rfl

theorem weighted_S (p q bx bw : ℕ) : weightedOrder (S p q bx bw) =
    min (((p - bx : ℕ) : ℝ) / 3) (((q - bw : ℕ) : ℝ) / 3) := by
  unfold weightedOrder
  rw [order_S]
  have hf : ((S p q bx bw).terms.filter fun t => t.exp != zPower 3) = [X p, Y q] := by
    simp [S, Z, X, Y, zPower]
  simp only [hf]
  simp only [List.map]
  rw [min2]
  simp [OMA.S_arxiv_2602_06553.residual, S, X, Y]

def Inv (n : ℕ) (s : State) : Prop :=
  ∃ p q bx bw, s = S p q bx bw ∧ 3 * n + 7 ≤ p ∧
    ((p = q ∧ bx = 0 ∧ bw = 3) ∨ (p + 3 = q ∧ bx = 3 ∧ bw = 0))

theorem inv_step (n : ℕ) (s : State) (h : Inv (n + 1) s) : Inv n (step s) := by
  obtain ⟨p, q, bx, bw, rfl, hp, h | h⟩ := h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [stepx _ _ _ _ le_rfl (by omega) (by omega)]
    exact ⟨p - 3, p, 3, 0, rfl, by omega, Or.inr ⟨by omega, rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [stepy _ _ _ _ (by omega) (by omega) (by omega)]
    exact ⟨p, p + 3 - 3, 0, 3, rfl, by omega, Or.inl ⟨by omega, rfl, rfl⟩⟩

theorem inv_next (i : ℕ) : ∀ (n : ℕ) (s : State), Inv (n + i) s → Inv n (next s i) := by
  induction i with
  | zero => intro n s h; exact h
  | succ i ih =>
    intro n s h
    have h' : Inv ((n + 1) + i) s := by
      have e : n + 1 + i = n + (i + 1) := by omega
      rw [e]; exact h
    exact inv_step n _ (ih (n + 1) s h')

theorem next_add (s : State) (a i : ℕ) : next s (a + i) = next (next s a) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show step (next s (a + i)) = step (next (next s a) i)
    rw [ih]

theorem inv_facts (s : State) (h : Inv 0 s) : 0 < weightedOrder s ∧ leadingRank s = 3 + 1 / 4 := by
  obtain ⟨p, q, bx, bw, rfl, hp, h⟩ := h
  refine ⟨?_, lead_S _ _ _ _⟩
  rw [weighted_S]
  have h1 : 0 < p - bx := by omega
  have h2 : 0 < q - bw := by omega
  have h1' : (0 : ℝ) < ((p - bx : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : (0 : ℝ) < ((q - bw : ℕ) : ℝ) := by exact_mod_cast h2
  exact lt_min (by positivity) (by positivity)

theorem phase1 (M : ℕ) (hM : 1 ≤ M) : ∀ i, i ≤ 2 * M + 1 →
    next (initialState [Z, X (12 * M), Y (6 * M)]) i = S (12 * M - 3 * i) (6 * M) (3 * i) 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    show step (next _ i) = _
    rw [ih (by omega), stepx _ _ _ _ (by omega) (by omega) (by omega)]
    have e1 : 12 * M - 3 * i - 3 = 12 * M - 3 * (i + 1) := by omega
    have e2 : 3 * i + 3 = 3 * (i + 1) := by omega
    rw [e1, e2]

theorem focused (M : ℕ) (hM : 1 ≤ M) : Focused [Z, X (12 * M), Y (6 * M)] := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨Or.inl rfl, ?_⟩
      simp only [X, degree]; omega
    · refine ⟨Or.inl rfl, ?_⟩
      simp only [Y, degree]; omega
  · have h1 : 6 ≤ 12 * M := by omega
    have h2 : 6 ≤ 6 * M := by omega
    simp [baseAxes, List.filter, pm_x, pm_y, pm_w, h1, h2]
  · intro a ha
    simp only [baseAxes, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rw [pm_x]; exact ⟨4 * M, by ring⟩
    · rw [pm_y]; exact ⟨2 * M, by ring⟩
    · rw [pm_w]; exact dvd_zero 3

end Fab4AN

open Fab4AN OMA.S_arxiv_2602_06553 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2602_06553.main) := by
  rintro ⟨m, hm, h⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = m + 2 := ⟨_, rfl⟩
  have hM : 1 ≤ M := by omega
  have hmono : ∀ i ≤ 2 * M + 1,
      monomialPhase (next (initialState [Z, X (12 * M), Y (6 * M)]) i) = false := by
    intro i hi
    rw [phase1 M hM i hi]
    exact mono_S _ _ _ _
  obtain ⟨j, hkj, hjk, hall⟩ := h _ (focused M hM) (2 * M + 1) hmono
  have hlt := hall (2 * M + 1) le_rfl
  have hk := phase1 M hM (2 * M + 1) le_rfl
  have hk1 : next (initialState [Z, X (12 * M), Y (6 * M)]) (2 * M + 1 + 1) =
      S (12 * M - 3 * (2 * M + 1)) (6 * M - 3) 0 3 := by
    show step (next _ (2 * M + 1)) = _
    rw [hk, stepy _ _ _ _ (by omega) (by omega) (by omega)]
  obtain ⟨i, rfl⟩ : ∃ i, j = (2 * M + 1 + 1) + i := ⟨j - (2 * M + 1 + 1), by omega⟩
  have hinv : Inv 0 (next (initialState [Z, X (12 * M), Y (6 * M)]) (2 * M + 1 + 1 + i)) := by
    rw [next_add, hk1]
    apply inv_next i 0
    exact ⟨12 * M - 3 * (2 * M + 1), 6 * M - 3, 0, 3, rfl, by omega, Or.inl ⟨by omega, rfl, rfl⟩⟩
  obtain ⟨hw, hl⟩ := inv_facts _ hinv
  have hwk : weightedOrder (next (initialState [Z, X (12 * M), Y (6 * M)]) (2 * M + 1)) = 0 := by
    rw [hk, weighted_S]
    have e : 12 * M - 3 * (2 * M + 1) - 3 * (2 * M + 1) = 0 := by omega
    rw [e]
    have : (0 : ℝ) ≤ ((6 * M - 0 : ℕ) : ℝ) / 3 := by positivity
    simpa using this
  have hlk : leadingRank (next (initialState [Z, X (12 * M), Y (6 * M)]) (2 * M + 1)) = 3 + 1 / 4 := by
    rw [hk]; exact lead_S _ _ _ _
  have r1 : ∀ s : State, (rank s).1 = leadingRank s := fun _ => rfl
  have r2 : ∀ s : State, (rank s).2.1 = weightedOrder s := fun _ => rfl
  unfold RankLT at hlt
  rw [r1, r1, r2, r2, hl, hlk, hwk] at hlt
  rcases hlt with h1 | ⟨_, h2 | ⟨h3, _⟩⟩
  · exact lt_irrefl _ h1
  · linarith
  · linarith
