import OMAStatements.S_mo_416266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by
  intro G _ _ H K hH hK
  have h1 : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
  have h2 : Nat.card K ∣ Nat.card G := Subgroup.card_subgroup_dvd_card K
  rw [hH] at h1
  rw [hK] at h2
  have hpos : 0 < Nat.card G := Nat.card_pos
  obtain ⟨a, ha⟩ := h1
  rw [ha] at h2 hpos ⊢
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hpos
    · exact h
  by_contra hlt
  have ha1 : a = 1 := by omega
  subst ha1
  norm_num at h2
