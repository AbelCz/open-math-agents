import OMAStatements.S_arxiv_1809_01262
import Mathlib

-- Credit: @AbelCz

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262.main := by
  intro P _ _ _ _ height K A h ν
  have h' := congrArg (fun f : P →₀ Polynomial ℤ => f ν) h
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply] at h'
  simp only [OMA.S_arxiv_1809_01262.layer, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at h'
  rw [Finset.sum_ite_eq'] at h'
  simp only [Finset.mem_univ, if_true] at h'
  rw [h', Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_filter, Finset.sum_eq_single ν]
  · by_cases hle : ν ≤ μ <;> simp [hle, mul_comm]
  · intro b _ hb; simp [hb]
  · intro hn; exact absurd (Finset.mem_univ ν) hn
