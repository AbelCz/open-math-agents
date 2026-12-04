import OMAStatements.S_arxiv_2604_26000

-- Problem: Cut and paste invariants of moduli spaces of stable maps to toric surfaces
-- Upstream: formal-conjectures statements/arxiv-2604.26000.lean:0 (declaration OMA.S_arxiv_2604_26000.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000.main := by
  intro V _ _ p q slope _ start hs
  constructor
  · rintro ⟨l, f, hl, hf, h⟩
    refine ⟨start / l, f / l, by positivity, by positivity, ?_⟩
    have h2 : l • slope = f • q - start • p := by rw [← h]; abel
    have h3 : slope = l⁻¹ • (l • slope) := by rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    rw [h3, h2, smul_sub, smul_smul, smul_smul, smul_neg, div_eq_inv_mul, div_eq_inv_mul]
    abel
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨start / a, b * start / a, by positivity, by positivity, ?_⟩
    rw [h, smul_add, smul_smul, smul_smul, smul_neg, div_mul_cancel₀ _ ha.ne']
    have : start / a * b = b * start / a := by ring
    rw [this]
    abel
