import OMAStatements.S_arxiv_1805_06062

-- Problem: On multiplying curves in the Kauffman bracket skein algebra of the thickened four-holed sphere
-- Upstream: formal-conjectures statements/arxiv-1805.06062.lean:0 (declaration OMA.S_arxiv_1805_06062.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q hd₁ hd₂ hq
  have key : |n₂ * q - d₂ * p| ≤
      (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    have e : n₂ * q - d₂ * p =
        (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
      field_simp
      ring
    calc |n₂ * q - d₂ * p|
        = |(q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p)| := by rw [← e]
      _ ≤ |(q / d₁) * (n₂ * d₁ - n₁ * d₂)| + |(d₂ / d₁) * (n₁ * q - d₁ * p)| := abs_add_le _ _
      _ = (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos hq hd₁), abs_of_pos (div_pos hd₂ hd₁)]
  refine ⟨key, ?_⟩
  intro h1 h2 h3
  rw [h1] at key
  have a1 : q / d₁ ≤ 1 := by rw [div_le_one hd₁]; exact h3
  have a2 : (d₂ / d₁) * |n₁ * q - d₁ * p| ≤ (d₂ / d₁) * d₁ :=
    mul_le_mul_of_nonneg_left h2 (div_pos hd₂ hd₁).le
  have a3 : (d₂ / d₁) * d₁ = d₂ := by field_simp
  linarith
