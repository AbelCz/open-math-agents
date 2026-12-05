import OMAStatements.S_mo_484571
import Mathlib

namespace Son18Pw

def f (e : ℕ) : ℕ := ∑ n ∈ Finset.Icc 1 24, n ^ e

lemma pw (m : ℕ) : m ^ 422 ≡ m ^ 2 [MOD 4900] := by
  have h4 : ∀ m : Fin 4, (m : ℕ) ^ 422 % 4 = (m : ℕ) ^ 2 % 4 := by decide +kernel
  have h25 : ∀ m : Fin 25, (m : ℕ) ^ 422 % 25 = (m : ℕ) ^ 2 % 25 := by decide +kernel
  have h49 : ∀ m : Fin 49, (m : ℕ) ^ 422 % 49 = (m : ℕ) ^ 2 % 49 := by decide +kernel
  have a4 : m ^ 422 ≡ m ^ 2 [MOD 4] := by
    have := h4 ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩
    unfold Nat.ModEq
    rw [Nat.pow_mod m 422, Nat.pow_mod m 2]
    exact this
  have a25 : m ^ 422 ≡ m ^ 2 [MOD 25] := by
    have := h25 ⟨m % 25, Nat.mod_lt _ (by norm_num)⟩
    unfold Nat.ModEq
    rw [Nat.pow_mod m 422, Nat.pow_mod m 2]
    exact this
  have a49 : m ^ 422 ≡ m ^ 2 [MOD 49] := by
    have := h49 ⟨m % 49, Nat.mod_lt _ (by norm_num)⟩
    unfold Nat.ModEq
    rw [Nat.pow_mod m 422, Nat.pow_mod m 2]
    exact this
  have b : m ^ 422 ≡ m ^ 2 [MOD 4 * 25] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).1 ⟨a4, a25⟩
  have c : m ^ 422 ≡ m ^ 2 [MOD 4 * 25 * 49] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).1 ⟨b, a49⟩
  simpa using c

lemma per_n (n e : ℕ) (he : 2 ≤ e) : n ^ (e + 420) ≡ n ^ e [MOD 4900] := by
  have h1 : n ^ (e + 420) = n ^ (e - 2) * n ^ 422 := by
    rw [← pow_add]; congr 1; omega
  have h2 : n ^ e = n ^ (e - 2) * n ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [h1, h2]
  exact Nat.ModEq.mul_left _ (pw n)

lemma per (e : ℕ) (he : 2 ≤ e) : f (e + 420) ≡ f e [MOD 4900] := by
  unfold f
  exact Nat.ModEq.sum (fun n _ => per_n n e he)

lemma per_k (e k : ℕ) (he : 2 ≤ e) : f (e + 420 * k) ≡ f e [MOD 4900] := by
  induction k with
  | zero => simpa using Nat.ModEq.refl (f e)
  | succ k ih =>
    have := per (e + 420 * k) (by omega)
    rw [show e + 420 * (k + 1) = e + 420 * k + 420 by ring]
    exact this.trans ih

lemma base : ∀ r : Fin 210, (r : ℕ) % 2 ≠ 0 → (r : ℕ) % 3 ≠ 0 → (r : ℕ) % 5 ≠ 0 → (r : ℕ) % 7 ≠ 0 →
    f (2 * (r : ℕ)) % 4900 = 0 := by
  unfold f
  decide +kernel

end Son18Pw

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  refine ⟨by decide +kernel, ?_⟩
  intro p hp h3
  have hf : ∀ e, ∑ n ∈ Finset.Icc 1 24, n ^ e = Son18Pw.f e := fun e => rfl
  rw [hf, Nat.dvd_iff_mod_eq_zero]
  show Son18Pw.f (2 * p) % 4900 = 0
  by_cases h5 : p = 5
  · subst h5; unfold Son18Pw.f; decide +kernel
  by_cases h7 : p = 7
  · subst h7; unfold Son18Pw.f; decide +kernel
  have hp2 : p % 2 ≠ 0 := by
    intro h
    have : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this
    omega
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 this
    omega
  have hp5 : p % 5 ≠ 0 := by
    intro h
    have : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 this
    omega
  have hp7 : p % 7 ≠ 0 := by
    intro h
    have : 7 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 this
    omega
  set r := p % 210 with hr
  have hr210 : r < 210 := Nat.mod_lt _ (by norm_num)
  have hr1 : r % 2 ≠ 0 := by omega
  have hr2 : r % 3 ≠ 0 := by omega
  have hr3 : r % 5 ≠ 0 := by omega
  have hr4 : r % 7 ≠ 0 := by omega
  have hbase := Son18Pw.base ⟨r, hr210⟩ hr1 hr2 hr3 hr4
  have hr0 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · omega
    · exact h
  have key := Son18Pw.per_k (2 * r) (p / 210 * 1) (by omega)
  have e : 2 * r + 420 * (p / 210 * 1) = 2 * p := by omega
  rw [e] at key
  have : Son18Pw.f (2 * p) % 4900 = Son18Pw.f (2 * r) % 4900 := key
  rw [this]
  exact hbase
