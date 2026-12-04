import OMAStatements.S_arxiv_2509_16868
import Mathlib

-- Credit: @AbelCz

lemma step_aux (a : ℤ → ℝ) (h0 : ∀ i, 0 ≤ a i) (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (hnz : ∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0) :
    ∀ n : ℕ, ∀ i : ℤ, a (i - ((n:ℤ) + 1)) * a (i + ((n:ℤ) + 1)) ≤ a (i - n) * a (i + n) := by
  intro n
  induction n with
  | zero => intro i; simpa [sq] using hlc i
  | succ n ih =>
    intro i
    have ih' := ih i
    push_cast
    set x := a (i - ((n:ℤ) + 1 + 1)) with hx
    set y := a (i + ((n:ℤ) + 1 + 1)) with hy
    by_cases hx0 : x = 0
    · rw [hx0]; simpa using mul_nonneg (h0 _) (h0 _)
    by_cases hy0 : y = 0
    · rw [hy0]; simpa using mul_nonneg (h0 _) (h0 _)
    have hmid : ∀ j, i - ((n:ℤ) + 1 + 1) < j → j < i + ((n:ℤ) + 1 + 1) → a j ≠ 0 :=
      fun j h1 h2 => hnz _ _ _ h1 h2 hx0 hy0
    have hp1 : 0 < a (i - n) := lt_of_le_of_ne (h0 _) (Ne.symm (hmid _ (by linarith) (by linarith)))
    have hp2 : 0 < a (i + n) := lt_of_le_of_ne (h0 _) (Ne.symm (hmid _ (by linarith) (by linarith)))
    have hq1 : 0 < a (i - (n+1)) := lt_of_le_of_ne (h0 _) (Ne.symm (hmid _ (by linarith) (by linarith)))
    have hq2 : 0 < a (i + (n+1)) := lt_of_le_of_ne (h0 _) (Ne.symm (hmid _ (by linarith) (by linarith)))
    have l1 := hlc (i - ((n:ℤ) + 1))
    rw [show i - ((n:ℤ) + 1) - 1 = i - ((n:ℤ) + 1 + 1) by ring,
      show i - ((n:ℤ) + 1) + 1 = i - n by ring] at l1
    have l2 := hlc (i + ((n:ℤ) + 1))
    rw [show i + ((n:ℤ) + 1) - 1 = i + n by ring,
      show i + ((n:ℤ) + 1) + 1 = i + ((n:ℤ) + 1 + 1) by ring] at l2
    -- l1 : x * a(i-n) ≤ a(i-(n+1))^2 ; l2 : a(i+n) * y ≤ a(i+(n+1))^2
    set P := a (i - ((n:ℤ) + 1)) * a (i + ((n:ℤ) + 1)) with hP
    set q := a (i - n) * a (i + n) with hq
    have hqpos : 0 < q := mul_pos hp1 hp2
    have hP0 : 0 ≤ P := mul_nonneg (h0 _) (h0 _)
    have hprod : (x * y) * q ≤ P ^ 2 := by
      have := mul_le_mul l1 l2 (mul_nonneg (h0 _) (h0 _)) (sq_nonneg _)
      calc (x * y) * q = (x * a (i - n)) * (a (i + n) * y) := by rw [hq]; ring
        _ ≤ a (i - ((n:ℤ) + 1)) ^ 2 * a (i + ((n:ℤ) + 1)) ^ 2 := this
        _ = P ^ 2 := by rw [hP]; ring
    have h2 : P ^ 2 ≤ P * q := by nlinarith
    have : (x * y) * q ≤ P * q := hprod.trans h2
    exact le_of_mul_le_mul_right this hqpos

open OMA.S_arxiv_2509_16868 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := by
  intro a h0 hlc hnz i k
  have chain : ∀ n : ℕ, a (i - n) * a (i + n) ≤ a i ^ 2 := by
    intro n
    induction n with
    | zero => simp [sq]
    | succ n ih =>
      have := step_aux a h0 hlc hnz n i
      push_cast
      exact this.trans ih
  rcases le_total 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact chain n
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hk)
    have : k = -(n:ℤ) := by omega
    subst this
    have := chain n
    rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
    exact this
