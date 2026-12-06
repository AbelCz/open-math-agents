import OMAStatements.S_arxiv_1807_08610

-- Problem: On walks avoiding a quadrant
-- Upstream: formal-conjectures statements/arxiv-1807.08610.lean:0 (declaration OMA.S_arxiv_1807_08610.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_1807_08610 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  constructor
  · simp only [lower, diag, walks]
    split_ifs <;> omega
  · intro n
    dsimp only
    have hsym : ∀ m a b, walks S m a b = walks S m b a := by
      intro m
      induction m with
      | zero => intro a b; simp only [walks]; split_ifs <;> omega
      | succ m ih =>
        intro a b
        simp only [walks]
        rw [ih (a-1) (b-1), ih (a+1) (b+1), ih (a-1) b, ih a (b-1), ih (a+1) b, ih a (b+1)]
        split_ifs <;> first | omega | (cases S.en <;> cases S.ws <;> simp [flag] <;> omega)
    have e1 : x = y → walks S n (x-1) y = walks S n x (y-1) := by
      intro h; subst h; exact hsym n (x-1) x
    have e2 : x = y → walks S n (x+1) y = walks S n x (y+1) := by
      intro h; subst h; exact hsym n (x+1) x
    have hneg : ∀ m a b, a < 0 → b < 0 → walks S m a b = 0 := by
      intro m a b ha hb
      cases m with
      | zero => simp only [walks]; split_ifs <;> omega
      | succ m => simp only [walks]; rw [if_pos ⟨ha, hb⟩]
    simp only [walks, lower, diag, axis, origin]
    have hx : x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 2 ≤ x := by omega
    have hy : y ≤ -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ 2 ≤ y := by omega
    have hd : x - y ≤ -2 ∨ x - y = -1 ∨ x = y ∨ x - y = 1 ∨ 2 ≤ x - y := by omega
    rcases hx with hx | hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy | hy <;>
      rcases hd with hd | hd | hd | hd | hd <;>
      first
      | (exfalso; omega)
      | (try simp only [e1 (by omega), e2 (by omega)]
         try subst hx
         try subst hy
         simp (disch := omega) only [if_pos, if_neg, Int.reduceAdd, Int.reduceSub, Int.reduceNeg,
           add_zero, zero_add, true_and, and_true, if_true, ite_true, hneg]
         ring)
