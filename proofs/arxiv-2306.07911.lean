import OMAStatements.S_arxiv_2306_07911

namespace Fab4Y
open Nat OMA.S_arxiv_2306_07911

theorem df_step (t : ℕ) : (2 * (t + 1) - 1)‼ = (2 * t + 1) * (2 * t - 1)‼ := by
  cases t with
  | zero => decide
  | succ s =>
    have h1 : 2 * (s + 1 + 1) - 1 = (2 * s + 1) + 2 := by omega
    have h2 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
    have h3 : 2 * (s + 1) + 1 = (2 * s + 1) + 2 := by omega
    rw [h1, h2, h3, Nat.doubleFactorial_add_two]

theorem fact_cb (t : ℕ) : t ! * centralBinom t = 2 ^ t * (2 * t - 1)‼ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Nat.succ_mul_centralBinom_succ t
    calc (t + 1)! * centralBinom (t + 1) = t ! * ((t + 1) * centralBinom (t + 1)) := by
          rw [Nat.factorial_succ]; ring
      _ = 2 * (2 * t + 1) * (t ! * centralBinom t) := by rw [h]; ring
      _ = 2 * (2 * t + 1) * (2 ^ t * (2 * t - 1)‼) := by rw [ih]
      _ = 2 ^ (t + 1) * (2 * (t + 1) - 1)‼ := by rw [df_step, pow_succ]; ring

theorem A (t : ℕ) : (t + 1)! * catalan t = (2 * t - 1)‼ * 2 ^ t := by
  calc (t + 1)! * catalan t = t ! * ((t + 1) * catalan t) := by rw [Nat.factorial_succ]; ring
    _ = t ! * centralBinom t := by rw [succ_mul_catalan_eq_centralBinom]
    _ = (2 * t - 1)‼ * 2 ^ t := by rw [fact_cb]; ring

theorem D (a m : ℕ) : (a + 2 * m)‼ = a‼ * ∏ i ∈ Finset.range m, (a + 2 + 2 * i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : a + 2 * (m + 1) = (a + 2 * m) + 2 := by ring
    rw [h, Nat.doubleFactorial_add_two, ih, Finset.prod_range_succ]
    ring

theorem thm (k m : ℕ) (hkm : 0 < k + m) :
    attachmentCount k m =
      ((4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1)) /
        ((2 * k)! * catalan (2 * k - 1)) := by
  unfold attachmentCount
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    simp only [if_true, Nat.add_sub_cancel]
    have h1 : 4 * 0 + 2 * (t + 1) - 3 = 2 * t - 1 := by omega
    have h2 : 2 * 0 + (t + 1) - 1 = t := by omega
    rw [h1, h2, A t]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [if_neg (by omega)]
    have h1 : 4 * (j + 1) + 2 * m - 3 = (4 * j + 1) + 2 * m := by omega
    have h2 : 2 * (j + 1) + m - 1 = (2 * j + 1) + m := by omega
    have h3 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    have h4 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have h5 : ∀ i, 2 * (4 * (j + 1) - 1 + 2 * i) = 2 * ((4 * j + 1) + 2 + 2 * i) := by
      intro i; omega
    have hA := A (2 * j + 1)
    have h6 : 2 * (2 * j + 1) - 1 = 4 * j + 1 := by omega
    rw [h6] at hA
    rw [h1, h2, h4, h3, hA, D, Finset.prod_congr rfl (fun i _ => h5 i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, pow_add]
    have hpos : 0 < (4 * j + 1)‼ * 2 ^ (2 * j + 1) := by positivity
    have e : ((4 * j + 1)‼ * ∏ i ∈ Finset.range m, (4 * j + 1 + 2 + 2 * i)) * (2 ^ (2 * j + 1) * 2 ^ m)
        = ((4 * j + 1)‼ * 2 ^ (2 * j + 1)) * (2 ^ m * ∏ i ∈ Finset.range m, (4 * j + 1 + 2 + 2 * i)) := by
      ring
    rw [e, Nat.mul_div_cancel_left _ hpos]

end Fab4Y

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m hkm
  exact Fab4Y.thm k m hkm
