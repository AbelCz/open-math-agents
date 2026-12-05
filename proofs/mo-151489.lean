import OMAStatements.S_mo_151489
import Mathlib

open scoped PowerSeries

namespace Son151489

noncomputable def ind (j : ℕ) : ℂ := if j.Prime then 1 else 0

lemma rec_of (P Q : Polynomial ℂ)
    (h : (Q : ℂ⟦X⟧) * PowerSeries.mk ind = (P : ℂ⟦X⟧)) :
    ∀ n, P.natDegree < n → Q.natDegree ≤ n →
      ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * ind (n - i) = 0 := by
  intro n hn hdn
  have h1 := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt hn] at h1
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (Q : ℂ⟦X⟧) * PowerSeries.coeff j (PowerSeries.mk ind))] at h1
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk] at h1
  rw [← h1]
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_range] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]


lemma ind_eq_iff {j k : ℕ} : ind j = ind k ↔ (j.Prime ↔ k.Prime) := by
  unfold ind
  by_cases hj : j.Prime <;> by_cases hk : k.Prime <;> simp [hj, hk]

lemma step_R (P Q : Polynomial ℂ) (hq : Q.coeff 0 ≠ 0)
    (h : (Q : ℂ⟦X⟧) * PowerSeries.mk ind = (P : ℂ⟦X⟧)) (n m : ℕ)
    (hn : P.natDegree + 1 ≤ n) (hm : P.natDegree + 1 ≤ m)
    (hw : ∀ i < Q.natDegree, ind (n + i) = ind (m + i)) :
    ind (n + Q.natDegree) = ind (m + Q.natDegree) := by
  have r1 := rec_of P Q h (n + Q.natDegree) (by omega) (by omega)
  have r2 := rec_of P Q h (m + Q.natDegree) (by omega) (by omega)
  rw [Finset.sum_range_succ'] at r1 r2
  have hs : ∑ i ∈ Finset.range Q.natDegree, Q.coeff (i + 1) * ind (n + Q.natDegree - (i + 1)) =
      ∑ i ∈ Finset.range Q.natDegree, Q.coeff (i + 1) * ind (m + Q.natDegree - (i + 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have e1 : n + Q.natDegree - (i + 1) = n + (Q.natDegree - (i + 1)) := by omega
    have e2 : m + Q.natDegree - (i + 1) = m + (Q.natDegree - (i + 1)) := by omega
    rw [e1, e2, hw _ (by omega)]
  simp only [Nat.sub_zero] at r1 r2
  have : Q.coeff 0 * ind (n + Q.natDegree) = Q.coeff 0 * ind (m + Q.natDegree) := by
    linear_combination r1 - r2 - hs
  exact mul_left_cancel₀ hq this


lemma periodic (P Q : Polynomial ℂ) (hq : Q.coeff 0 ≠ 0)
    (h : (Q : ℂ⟦X⟧) * PowerSeries.mk ind = (P : ℂ⟦X⟧)) :
    ∃ n' T : ℕ, 0 < T ∧ ∀ x, n' ≤ x → ind x = ind (x + T) := by
  set d := Q.natDegree with hd
  set N := P.natDegree + 1 with hN
  let f : ℕ → (Fin d → Bool) := fun k i => decide ((N + k + i).Prime)
  obtain ⟨x, y, hxy, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm hf.symm (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
  have hw0 : ∀ i < d, ind (N + x + i) = ind (N + y + i) := by
    intro i hi
    have := congrFun hf ⟨i, hi⟩
    simp only [f, decide_eq_decide] at this
    exact ind_eq_iff.2 this
  have key : ∀ k, (∀ i < d, ind (N + x + k + i) = ind (N + y + k + i)) := by
    intro k
    induction k with
    | zero => simpa using hw0
    | succ k ih =>
      intro i hi
      by_cases hid : i + 1 < d
      · have := ih (i + 1) hid
        have e1 : N + x + (k + 1) + i = N + x + k + (i + 1) := by ring
        have e2 : N + y + (k + 1) + i = N + y + k + (i + 1) := by ring
        rw [e1, e2]; exact this
      · have hi' : i + 1 = d := by omega
        have := step_R P Q hq h (N + x + k) (N + y + k) (by omega) (by omega) ih
        have e1 : N + x + (k + 1) + i = N + x + k + d := by omega
        have e2 : N + y + (k + 1) + i = N + y + k + d := by omega
        rw [e1, e2]; exact this
  have key2 : ∀ k, ind (N + x + d + k) = ind (N + y + d + k) := by
    intro k
    have := step_R P Q hq h (N + x + k) (N + y + k) (by omega) (by omega) (key k)
    have e1 : N + x + d + k = N + x + k + d := by ring
    have e2 : N + y + d + k = N + y + k + d := by ring
    rw [e1, e2]; exact this
  refine ⟨N + x + d, y - x, by omega, fun z hz => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hz
  have := key2 k
  have e : N + x + d + k + (y - x) = N + y + d + k := by omega
  rw [e]; exact this

end Son151489

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  intro F
  rintro ⟨P, Q, hq, h⟩
  have hF : F = PowerSeries.mk Son151489.ind := by
    ext n; simp [F, Son151489.ind]
  rw [hF] at h
  obtain ⟨n', T, hT, hper⟩ := Son151489.periodic P Q hq h
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (n' + 1)
  have hk : ∀ k : ℕ, Son151489.ind (p + k * T) = 1 := by
    intro k
    induction k with
    | zero => simp [Son151489.ind, hp]
    | succ k ih =>
      have := hper (p + k * T) (by nlinarith)
      have e : p + k * T + T = p + (k + 1) * T := by ring
      rw [e] at this
      rw [← this, ih]
  have h1 := hk p
  have hnp : ¬ (p + p * T).Prime := by
    have : p + p * T = p * (T + 1) := by ring
    rw [this]
    exact Nat.not_prime_mul hp.one_lt.ne' (by omega)
  simp [Son151489.ind, hnp] at h1

