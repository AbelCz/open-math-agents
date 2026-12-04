import OMAStatements.S_mo_457470
import Mathlib

-- Problem: On the integer of the form p^a q^b closest to a given integer N
-- Upstream: formal-conjectures statements/mo-457470.lean:0 (declaration OMA.S_mo_457470.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- For each admissible b the best a is log_p (N / q^b); the supremum over b is attained.

open OMA.S_mo_457470

theorem OMA.solution : type_of% @OMA.S_mo_457470.main := by
  intro p q N hp hq _ hN
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hN0 : N ≠ 0 := hN.ne'
  have hterm : ∀ b ∈ Finset.range (Nat.log q N + 1),
      p ^ Nat.log p (N / q ^ b) * q ^ b ≤ N := by
    intro b hb
    have hb' : b ≤ Nat.log q N := by rw [Finset.mem_range] at hb; omega
    have hqb : q ^ b ≤ N := Nat.pow_le_of_le_log hN0 hb'
    have hqpos : 0 < q ^ b := by positivity
    have hdiv : N / q ^ b ≠ 0 := (Nat.div_pos hqb hqpos).ne'
    calc p ^ Nat.log p (N / q ^ b) * q ^ b ≤ (N / q ^ b) * q ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_log_le_self p hdiv)
      _ ≤ N := Nat.div_mul_le_self N (q ^ b)
  constructor
  · obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (Nat.log q N + 1))
      ⟨0, by simp⟩ (fun b => p ^ Nat.log p (N / q ^ b) * q ^ b)
    refine ⟨?_, Nat.log p (N / q ^ b), b, ?_⟩
    · unfold closest; rw [hsup]; exact hterm b hb
    · unfold closest; rw [hsup]
  · rintro m ⟨hm, a, b, rfl⟩
    have hppos : 0 < p ^ a := by positivity
    have hqpos : 0 < q ^ b := by positivity
    have hqb : q ^ b ≤ N := le_trans (Nat.le_mul_of_pos_left _ hppos) hm
    have hb : b ≤ Nat.log q N := Nat.le_log_of_pow_le hq1 hqb
    have hpa : p ^ a ≤ N / q ^ b := (Nat.le_div_iff_mul_le hqpos).mpr hm
    have ha : a ≤ Nat.log p (N / q ^ b) := Nat.le_log_of_pow_le hp1 hpa
    have h1 : p ^ a * q ^ b ≤ p ^ Nat.log p (N / q ^ b) * q ^ b :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ha)
    exact h1.trans (Finset.le_sup (f := fun b => p ^ Nat.log p (N / q ^ b) * q ^ b)
      (Finset.mem_range.mpr (by omega)))
