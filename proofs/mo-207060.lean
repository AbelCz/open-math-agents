import OMAStatements.S_mo_207060
import Mathlib

open OMA.S_mo_207060 in
theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q hpq h1 h2
  have hc : crossProduct ω (p - q) = 0 := by
    have : crossProduct ω (p - q) = crossProduct ω p - crossProduct ω q := by
      rw [map_sub]
    rw [this]
    have a1 : crossProduct ω p = -v := by
      have := h1; rw [add_eq_zero_iff_eq_neg'] at this; exact this
    have a2 : crossProduct ω q = -v := by
      have := h2; rw [add_eq_zero_iff_eq_neg'] at this; exact this
    rw [a1, a2, sub_self]
  refine ⟨hc, ?_⟩
  intro hli
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hpq
  set d := p - q with hdd
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  have c2 := congrFun hc 2
  simp [cross_apply] at c0 c1 c2
  rw [LinearIndependent.pair_iff] at hli
  have key : ∃ t : ℝ, ω + t • d = 0 := by
    by_cases h0 : d 0 = 0
    · by_cases h1' : d 1 = 0
      · have h2' : d 2 ≠ 0 := by
          intro h2'
          apply hd
          ext i; fin_cases i <;> simp [h0, h1', h2']
        refine ⟨-(ω 2 / d 2), ?_⟩
        ext i; fin_cases i <;> simp <;> field_simp <;> nlinarith
      · refine ⟨-(ω 1 / d 1), ?_⟩
        ext i; fin_cases i <;> simp <;> field_simp <;> nlinarith
    · refine ⟨-(ω 0 / d 0), ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp <;> nlinarith
  obtain ⟨t, ht⟩ := key
  have := hli 1 t (by simpa using ht)
  simp at this
