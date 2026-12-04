import OMAStatements.S_mo_296529
import Mathlib.RingTheory.PowerSeries.Inverse

namespace OMA.Aux296529

open OMA.S_mo_296529

theorem frob (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if Even n then PowerSeries.coeff (n / 2) f else 0 := by
  classical
  rw [pow_two, PowerSeries.coeff_mul,
    ← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal n) (fun p => p.1 = p.2)]
  have hz : ∑ p ∈ (Finset.antidiagonal n).filter (fun p => ¬ p.1 = p.2),
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = 0 := by
    apply Finset.sum_involution (fun p _ => p.swap)
    · intro p hp
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (PowerSeries.coeff p.2 f)]
      have h : ∀ a : ZMod 2, a + a = 0 := by decide
      exact h _
    · intro p hp _ h
      have h1 := congrArg Prod.fst h
      simp only [Prod.fst_swap] at h1
      exact (Finset.mem_filter.mp hp).2 h1.symm
    · intro p hp
      simp
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      rw [Finset.mem_antidiagonal] at hp'
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      show p.2 + p.1 = n ∧ ¬ p.2 = p.1
      exact ⟨by omega, fun h => hp'.2 h.symm⟩
  rw [hz, add_zero]
  have hsq : ∀ a : ZMod 2, a * a = a := by decide
  split_ifs with he
  · obtain ⟨k, hk⟩ := he
    have : (Finset.antidiagonal n).filter (fun p => p.1 = p.2) = {(k, k)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [this, Finset.sum_singleton]
    have : n / 2 = k := by omega
    rw [this]
    exact hsq _
  · have : (Finset.antidiagonal n).filter (fun p => p.1 = p.2) = ∅ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.notMem_empty, iff_false,
        not_and]
      intro h1 h2
      exact he ⟨i, by omega⟩
    rw [this, Finset.sum_empty]

theorem hB (n : ℕ) : n ∈ B ↔ n % 4 ≤ 1 ∧ n / 4 ∈ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [B]
  · unfold B
    simp only [Set.mem_setOf_eq]
    rw [Nat.digits_def' (by norm_num) hpos]
    simp [List.forall_mem_cons]

theorem hSodd (n : ℕ) (hn : n % 2 = 1) : n ∈ S ↔ 4 ∣ n - 1 ∧ (n - 1) / 4 ∈ B := by
  constructor
  · rintro (h | ⟨a, b, hb, h⟩)
    · omega
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · have : n - 1 = 4 * b := by omega
        rw [this]
        exact ⟨Dvd.intro _ rfl, by simpa using hb⟩
      · exfalso
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [pow_succ, mul_assoc] at h
        have : n = 2 ^ a' * (2 * (1 + 4 * b)) := h
        have h2 : 2 ∣ n := ⟨2 ^ a' * (1 + 4 * b), by rw [this]; ring⟩
        omega
  · rintro ⟨⟨c, hc⟩, hb⟩
    right
    refine ⟨0, (n - 1) / 4, hb, ?_⟩
    omega

theorem hSeven (n : ℕ) (hn : n % 2 = 0) : n ∈ S ↔ n / 2 ∈ S := by
  constructor
  · rintro (h | ⟨a, b, hb, h⟩)
    · left; omega
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · omega
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        right
        refine ⟨a', b, hb, ?_⟩
        have : n = 2 * (2 ^ a' * (1 + 4 * b)) := by rw [h]; ring
        omega
  · rintro (h | ⟨a, b, hb, h⟩)
    · left; omega
    · right
      refine ⟨a + 1, b, hb, ?_⟩
      have : n = 2 * (n / 2) := by omega
      rw [this, h]; ring

end OMA.Aux296529

open OMA.Aux296529 OMA.S_mo_296529 in
theorem OMA.solution : type_of% @OMA.S_mo_296529.main := by
  classical
  set P : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if n ∈ B then 1 else 0 with hPdef
  have hc : ∀ k, PowerSeries.coeff k P = if k ∈ B then 1 else 0 := by
    intro k; rw [hPdef, PowerSeries.coeff_mk]
  have hP4 : ∀ n, PowerSeries.coeff n (P ^ 4) = if 4 ∣ n ∧ n / 4 ∈ B then 1 else 0 := by
    intro n
    rw [show P ^ 4 = (P ^ 2) ^ 2 by ring, frob, frob, hc]
    have e : n / 2 / 2 = n / 4 := by omega
    have hiff : (Even n ∧ Even (n / 2)) ↔ 4 ∣ n := by
      rw [Nat.even_iff, Nat.even_iff]; omega
    rw [e]
    by_cases he : Even n <;> by_cases he2 : Even (n / 2) <;> simp [he, he2, ← hiff]
  have hP : P = (1 + PowerSeries.X) * P ^ 4 := by
    ext n
    rw [add_mul, one_mul, map_add]
    rcases n with _ | m
    · rw [PowerSeries.coeff_zero_X_mul, hP4, hPdef, PowerSeries.coeff_mk]
      simp
    · rw [PowerSeries.coeff_succ_X_mul, hP4, hP4, hPdef, PowerSeries.coeff_mk]
      have hiff : m + 1 ∈ B ↔ (4 ∣ m + 1 ∧ (m + 1) / 4 ∈ B) ∨ (4 ∣ m ∧ m / 4 ∈ B) := by
        rw [hB]
        constructor
        · rintro ⟨hmod, hdiv⟩
          have : (m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1 := by omega
          rcases this with h | h
          · exact Or.inl ⟨Nat.dvd_of_mod_eq_zero h, hdiv⟩
          · have e : (m + 1) / 4 = m / 4 := by omega
            exact Or.inr ⟨Nat.dvd_of_mod_eq_zero (by omega), e ▸ hdiv⟩
        · rintro (⟨hd, hdiv⟩ | ⟨hd, hdiv⟩)
          · exact ⟨by omega, hdiv⟩
          · have e : (m + 1) / 4 = m / 4 := by omega
            exact ⟨by omega, e ▸ hdiv⟩
      have hx : ¬ ((4 ∣ m + 1 ∧ (m + 1) / 4 ∈ B) ∧ (4 ∣ m ∧ m / 4 ∈ B)) := by
        rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
        omega
      by_cases h1 : (4 ∣ m + 1 ∧ (m + 1) / 4 ∈ B) <;> by_cases h2 : (4 ∣ m ∧ m / 4 ∈ B)
      · exact absurd ⟨h1, h2⟩ hx
      · rw [if_pos (hiff.mpr (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
      · rw [if_pos (hiff.mpr (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (fun h => (hiff.mp h).elim h1 h2), if_neg h1, if_neg h2, add_zero]
  have hJ : J + J ^ 2 = PowerSeries.X * P ^ 4 := by
    ext n
    rw [map_add, frob]
    have hJc : ∀ k, PowerSeries.coeff k J = if k ∈ S then 1 else 0 := by
      intro k; rw [J, PowerSeries.coeff_mk]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases n with _ | m
    · have h0 : (0 : ℕ) ∈ S := Or.inl rfl
      rw [PowerSeries.coeff_zero_X_mul, hJc]
      simp [h0, h11]
    · rw [PowerSeries.coeff_succ_X_mul, hP4, hJc, hJc]
      by_cases he : Even (m + 1)
      · have hmod : (m + 1) % 2 = 0 := Nat.even_iff.mp he
        have hn4 : ¬ (4 ∣ m ∧ m / 4 ∈ B) := fun h => by have := h.1; omega
        rw [if_pos he, if_neg hn4]
        by_cases hs : m + 1 ∈ S
        · rw [if_pos hs, if_pos ((hSeven _ hmod).mp hs), h11]
        · rw [if_neg hs, if_neg (fun h => hs ((hSeven _ hmod).mpr h)), add_zero]
      · have hmod : (m + 1) % 2 = 1 := by
          rw [Nat.even_iff] at he; omega
        rw [if_neg he, add_zero]
        have := hSodd (m + 1) hmod
        simp only [Nat.add_sub_cancel] at this
        by_cases hs : m + 1 ∈ S
        · rw [if_pos hs, if_pos (this.mp hs)]
        · rw [if_neg hs, if_neg (fun h => hs (this.mpr h))]
  have hPu : IsUnit P := by
    have h0 : (0 : ℕ) ∈ B := by simp [B]
    have hcc : PowerSeries.constantCoeff P = ((1 : (ZMod 2)ˣ) : ZMod 2) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc, if_pos h0]; rfl
    exact IsUnit.of_mul_eq_one _ (PowerSeries.mul_invOfUnit P 1 hcc)
  have h1 : (1 + PowerSeries.X) * P ^ 3 = 1 := by
    have : P * ((1 + PowerSeries.X) * P ^ 3) = P * 1 := by
      rw [mul_one]
      conv_rhs => rw [hP]
      ring
    exact hPu.mul_left_cancel this
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    have h : (2 : ZMod 2) = 0 := by decide
    have := congrArg (PowerSeries.C (R := ZMod 2)) h
    rw [map_ofNat, map_zero] at this
    exact this
  have h4 : (1 + PowerSeries.X ^ 4 : PowerSeries (ZMod 2)) = (1 + PowerSeries.X) ^ 4 := by
    have e : (1 + PowerSeries.X : PowerSeries (ZMod 2)) ^ 4 = 1 + PowerSeries.X ^ 4 +
        2 * (2 * PowerSeries.X + 3 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) := by ring
    rw [e, h2]; ring
  rw [hJ, h4]
  calc (PowerSeries.X * P ^ 4) ^ 3 * (1 + PowerSeries.X) ^ 4
      = PowerSeries.X ^ 3 * ((1 + PowerSeries.X) * P ^ 3) ^ 4 := by ring
    _ = PowerSeries.X ^ 3 := by rw [h1]; ring
