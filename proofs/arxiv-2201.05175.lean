import OMAStatements.S_arxiv_2201_05175

-- Problem: Stationary States of the One-Dimensional Discrete-Time Facilitated Symmetric Exclusion Process
-- Upstream: formal-conjectures statements/arxiv-2201.05175.lean:0 (declaration OMA.S_arxiv_2201_05175.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2201_05175 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175.main := by
  intro σ n j hS hA i
  obtain ⟨s1, s2, s3⟩ := hS i
  obtain ⟨t1, t2, -⟩ := hS (i + 1)
  obtain ⟨a1, a2, a3⟩ := hA i
  obtain ⟨b1, b2, b3⟩ := hA (i - 1)
  obtain ⟨c1, c2, c3⟩ := hA (i + 1)
  rw [sub_add_cancel] at b3
  have e : i + 1 - 1 = i := by ring
  refine ⟨?_, ?_, ?_⟩
  · unfold update
    omega
  · unfold update
    rw [e]
    omega
  · unfold update
    rw [← s3]
    push_cast
    have h2 : ((j (i - 1) : ℤ) : ZMod 2) - ((j i : ℤ) : ZMod 2) = 0 := by
      rcases a1 with h | h <;> rcases b1 with g | g <;> rw [h, g] <;> decide
    linear_combination h2
