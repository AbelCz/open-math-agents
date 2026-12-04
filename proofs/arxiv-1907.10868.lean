import OMAStatements.S_arxiv_1907_10868
import Mathlib

namespace OMA.S_arxiv_1907_10868

private lemma clear (x y : ℚ) (n : ℕ) (h : x ^ 2 + y ^ 2 = (n : ℚ)) :
    ∃ a b c : ℕ, c ≠ 0 ∧ a ^ 2 + b ^ 2 = n * c ^ 2 := by
  refine ⟨(x.num * y.den).natAbs, (y.num * x.den).natAbs, x.den * y.den,
    Nat.mul_ne_zero x.den_nz y.den_nz, ?_⟩
  have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  have hq : ((x.num * y.den : ℤ) : ℚ) ^ 2 + ((y.num * x.den : ℤ) : ℚ) ^ 2 =
      (n : ℚ) * ((x.den * y.den : ℕ) : ℚ) ^ 2 := by
    push_cast
    rw [hx, hy, ← h]
    ring
  have hz : (x.num * y.den : ℤ) ^ 2 + (y.num * x.den : ℤ) ^ 2 =
      (n : ℤ) * ((x.den * y.den : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast hq
  have hz2 : (((x.num * y.den).natAbs : ℤ)) ^ 2 + (((y.num * x.den).natAbs : ℤ)) ^ 2 =
      (n : ℤ) * ((x.den * y.den : ℕ) : ℤ) ^ 2 := by
    rw [Int.natAbs_sq, Int.natAbs_sq]
    exact hz
  exact_mod_cast hz2

private lemma sq_mod4 (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have h := Nat.mod_lt x (by norm_num : 4 > 0)
  rw [Nat.pow_mod]
  interval_cases (x % 4) <;> simp

private lemma nosum (N K a b c : ℕ) (hN : N % 4 = 3) (hK : K ≠ 0) (hcop : Nat.Coprime N K)
    (hc : c ≠ 0) (h : a ^ 2 + b ^ 2 = N * K * c ^ 2) : False := by
  have hN0 : N ≠ 0 := by omega
  have hall : ∀ q ∈ N.primeFactors, q % 4 = 3 → Even (padicValNat q N) := by
    intro q hq hq4
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨hqp⟩
    have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hne : N * K * c ^ 2 ≠ 0 := by positivity
    have hmem : q ∈ (N * K * c ^ 2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqp, Dvd.dvd.mul_right (Dvd.dvd.mul_right hqN K) _, hne⟩
    have hev := (Nat.eq_sq_add_sq_iff.mp ⟨a, b, h.symm⟩) q hmem hq4
    have hK0 : padicValNat q K = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hqK
      have := Nat.dvd_gcd hqN hqK
      rw [hcop.gcd_eq_one] at this
      exact hqp.one_lt.ne' (Nat.dvd_one.mp this)
    rw [padicValNat.mul (Nat.mul_ne_zero hN0 hK) (pow_ne_zero 2 hc), padicValNat.mul hN0 hK,
      padicValNat.pow, hK0, add_zero] at hev
    rcases hev with ⟨r, hr⟩
    exact ⟨r - padicValNat q c, by omega⟩
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hall
  have h1 := sq_mod4 x
  have h2 := sq_mod4 y
  omega

private lemma m_succ (j : ℕ) : m (j + 1) = ∏ l : Fin (j + 1), (2 * m l ^ 4 + 1) := by
  rw [m]

private lemma m_odd (j : ℕ) : Odd (m j) := by
  cases j with
  | zero => rw [m]; exact odd_one
  | succ j =>
    rw [m_succ]
    exact Finset.prod_induction _ (fun n => Odd n) (fun a b => Odd.mul) odd_one
      (fun l _ => ⟨m l ^ 4, by ring⟩)

private lemma N_mod (j : ℕ) : (2 * m j ^ 4 + 1) % 4 = 3 := by
  obtain ⟨s, hs⟩ := (m_odd j).pow (n := 4)
  omega

private lemma N_cop {j k : ℕ} (hjk : j < k) :
    Nat.Coprime (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hdvd : (2 * m j ^ 4 + 1) ∣ m (k' + 1) := by
    rw [m_succ]
    exact Finset.dvd_prod_of_mem (fun l : Fin (k' + 1) => 2 * m l ^ 4 + 1)
      (Finset.mem_univ (⟨j, hjk⟩ : Fin (k' + 1)))
  have hc : Nat.Coprime (m (k' + 1)) (2 * m (k' + 1) ^ 4 + 1) := by
    have : 2 * m (k' + 1) ^ 4 + 1 = (2 * m (k' + 1) ^ 3) * m (k' + 1) + 1 := by ring
    rw [this, Nat.coprime_mul_right_add_right]
    exact Nat.coprime_one_right _
  exact Nat.Coprime.coprime_dvd_left hdvd hc

end OMA.S_arxiv_1907_10868

open OMA.S_arxiv_1907_10868 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main := by
  refine ⟨?_, ?_⟩
  · rintro j ⟨x, y, -, h⟩
    obtain ⟨a, b, c, hc, habc⟩ := clear x y _ h
    exact nosum (2 * m j ^ 4 + 1) 1 a b c (N_mod j) one_ne_zero (Nat.coprime_one_right _) hc
      (by rw [mul_one]; exact habc)
  · rintro j k hjk ⟨x, y, -, h⟩
    have hNk : ((2 * m k ^ 4 + 1 : ℕ) : ℚ) ≠ 0 := by
      have h0 : (2 * m k ^ 4 + 1 : ℕ) ≠ 0 := by omega
      exact_mod_cast h0
    have h' : (x * ((2 * m k ^ 4 + 1 : ℕ) : ℚ)) ^ 2 + (y * ((2 * m k ^ 4 + 1 : ℕ) : ℚ)) ^ 2 =
        (((2 * m j ^ 4 + 1) * (2 * m k ^ 4 + 1) : ℕ) : ℚ) := by
      rw [mul_pow, mul_pow, ← add_mul, h, Nat.cast_mul]
      field_simp
    obtain ⟨a, b, c, hc, habc⟩ := clear _ _ _ h'
    have hcop : Nat.Coprime (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) := by
      rcases lt_or_gt_of_ne hjk with h1 | h1
      · exact N_cop h1
      · exact (N_cop h1).symm
    exact nosum (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) a b c (N_mod j) (Nat.succ_ne_zero _) hcop hc
      habc
