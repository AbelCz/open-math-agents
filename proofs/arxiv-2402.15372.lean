import OMAStatements.S_arxiv_2402_15372
import Mathlib

-- Problem: The sandpile model on the complete split graph: $q,t$-Schröder polynomials, sawtooth polyominoes, and a cycle lemma
-- Upstream: formal-conjectures statements/arxiv-2402.15372.lean:0 (declaration OMA.S_arxiv_2402_15372.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d _ u _ hd
  have hN : (0 : ℤ) < (n : ℤ) + d + 1 := by omega
  constructor
  · intro h
    unfold OMA.S_arxiv_2402_15372.cliqueWeight
    apply Finset.sum_eq_zero
    intro i _
    exact Int.ediv_eq_zero_of_lt (h i).1 (by have := (h i).2; omega)
  · intro hs
    unfold OMA.S_arxiv_2402_15372.cliqueWeight at hs
    have key : ∀ i j, u i / ((n : ℤ) + d + 1) ≤ u j / ((n : ℤ) + d + 1) + 1 := by
      intro i j
      have h1 : u j < (u j / ((n : ℤ) + d + 1) + 1) * ((n : ℤ) + d + 1) :=
        (Int.ediv_lt_iff_lt_mul hN).mp (by omega)
      have h2 : u i / ((n : ℤ) + d + 1) < u j / ((n : ℤ) + d + 1) + 1 + 1 := by
        rw [Int.ediv_lt_iff_lt_mul hN]
        have := hd i j
        nlinarith
      omega
    have hz : ∀ i, u i / ((n : ℤ) + d + 1) = 0 := by
      intro i
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hall : ∀ j, u j / ((n : ℤ) + d + 1) ≤ 0 := by
          intro j; have := key j i; omega
        have : ∑ j, u j / ((n : ℤ) + d + 1) ≤ u i / ((n : ℤ) + d + 1) := by
          calc ∑ j, u j / ((n : ℤ) + d + 1)
              ≤ ∑ j, (if j = i then u i / ((n : ℤ) + d + 1) else 0) := by
                apply Finset.sum_le_sum
                intro j _
                by_cases h : j = i
                · subst h; simp
                · simp [h]; exact hall j
            _ = _ := by simp
        omega
      · have hall : ∀ j, 0 ≤ u j / ((n : ℤ) + d + 1) := by
          intro j; have := key i j; omega
        have : u i / ((n : ℤ) + d + 1) ≤ ∑ j, u j / ((n : ℤ) + d + 1) :=
          Finset.single_le_sum (f := fun j => u j / ((n : ℤ) + d + 1)) (fun j _ => hall j) (Finset.mem_univ i)
        omega
    intro i
    have h := hz i
    have a : (0:ℤ) ≤ u i / ((n : ℤ) + d + 1) := by omega
    have b : u i / ((n : ℤ) + d + 1) < 1 := by omega
    rw [Int.le_ediv_iff_mul_le hN] at a
    rw [Int.ediv_lt_iff_lt_mul hN] at b
    constructor <;> nlinarith
