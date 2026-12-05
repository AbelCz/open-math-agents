import OMAStatements.S_mo_248770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by
  refine ⟨fun c => ?_, fun l hl => ⟨by positivity, by ring⟩⟩
  intro p hp q hq a b ha hb hab
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    nlinarith [hc, mul_nonneg ha (sub_nonneg.2 hp1), mul_nonneg hb (sub_nonneg.2 hq1)]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst]
    rw [hp2, hq2]; ring
