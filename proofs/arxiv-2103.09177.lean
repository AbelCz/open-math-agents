import OMAStatements.S_arxiv_2103_09177
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2103_09177 in
open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177.main := by
  intro F ι _ classes risk empirical penalty erm chosen hbdd hmem hmin hsel best
  refine ⟨fun hdev => ?_, fun hmc hmp opt hopt hoptmin h9 => ?_⟩
  · apply le_csInf ⟨_, mem_range_self chosen⟩
    rintro _ ⟨r, rfl⟩
    have hs : risk (erm chosen) - 2 * penalty r ≤ sInf (risk '' classes r) := by
      apply le_csInf ⟨_, mem_image_of_mem _ (hmem r)⟩
      rintro _ ⟨f, hf, rfl⟩
      have d1 := hdev chosen (erm chosen) (hmem chosen)
      have d2 := hdev r f hf
      have d3 := hmin r f hf
      have d4 := hsel r
      have d5 := abs_le.1 d1
      have d6 := abs_le.1 d2
      linarith [d5.1, d5.2, d6.1, d6.2]
    linarith
  · have hp : ∀ r, 0 ≤ penalty r := fun r => by
      have := (h9 r (opt r) (hopt r)).1
      linarith
    have key : ∀ r, risk (erm chosen) ≤ risk (opt r) + 3 * penalty r := by
      intro r
      have hg := hmem chosen
      have hsel' := hsel r
      have hmo := hmin r (opt r) (hopt r)
      have hpc := hp chosen
      have hpr := hp r
      rcases le_total chosen r with hc | hc
      · have hg' : erm chosen ∈ classes r := hmc hc hg
        have := (h9 r (erm chosen) hg').1
        linarith
      · have ho' : opt r ∈ classes chosen := hmc hc (hopt r)
        have hgg := (h9 chosen (erm chosen) hg).1
        have hoo := (h9 chosen (opt r) ho').2
        have hge := hmin chosen (opt chosen) (hopt chosen)
        have hmo2 := hoptmin chosen (erm chosen) hg
        have hmo3 := hoptmin chosen (opt r) ho'
        have hh := (h9 chosen (opt r) ho').2
        have hh2 := (h9 chosen (erm chosen) hg).1
        linarith
    apply le_csInf ⟨_, mem_range_self chosen⟩
    rintro _ ⟨r, rfl⟩
    have : sInf (risk '' classes r) = risk (opt r) := by
      apply IsLeast.csInf_eq
      refine ⟨mem_image_of_mem _ (hopt r), ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      exact hoptmin r f hf
    simp only [this]
    linarith [key r]
