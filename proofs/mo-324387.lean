import OMAStatements.S_mo_324387
import Mathlib

open OMA.S_mo_324387 in
theorem OMA.solution : type_of% @OMA.S_mo_324387.main := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  show ((3 * 5 ^ 2 + 5) / (2 * 2) : OMA.S_mo_324387.F) ^ 2 - 2 * 5 = 5 ∧ _ ∧ _
  decide +kernel
