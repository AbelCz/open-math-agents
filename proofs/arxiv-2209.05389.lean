import OMAStatements.S_arxiv_2209_05389

open OMA.S_arxiv_2209_05389 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := by
  intro N s q lam A B C D hN hs hs1 hq1 hq2 hA hB hC hD E1 E2
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hsN : 0 < 4 * s / N := by positivity
  have hq : 2 < q := by linarith
  have hq0 : q ≠ 0 := by linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, D = q * d := ⟨D / q, by field_simp⟩
  subst hd
  have r1 : 2 * (N : ℝ) / q * (q * d) = 2 * N * d := by field_simp
  have r2 : (q - 2) / (2 * q) * N * (q * d) = (q - 2) / 2 * N * d := by field_simp
  have r3 : (2 * (N : ℝ) / q - (N - 2 * s)) * (q * d) = (2 * N - (N - 2 * s) * q) * d := by
    field_simp
  have r4 : 1 / q * (q * d) = d := by field_simp
  rw [r1] at E2
  have hden : 0 < 2 * (N : ℝ) - (N - 2 * s) * q := by linarith
  have hnum : 0 < (q - 2) * N - 4 * s := by
    have : 4 * s / N * N = 4 * s := by field_simp
    nlinarith
  have hk : 0 < kexp N s q := div_pos hnum hden
  have hk1 : (1 + kexp N s q) * (2 * (N : ℝ) - (N - 2 * s) * q) = 2 * s * (q - 2) := by
    unfold kexp
    rw [add_mul, div_mul_cancel₀ _ hden.ne']
    ring
  set m := 1 + kexp N s q with hm
  have hmpos : 0 < m := by linarith
  have c2 : 2 * (1 + s) * B - 2 * s * lam * C = (2 * N - (N - 2 * s) * q) * d := by
    linear_combination E2 - (N - 2 * s) * E1
  have c4 : Φ lam q A B C (q * d) = (1 + s) / (2 * s) * m * B - m * lam / 2 * C := by
    have e : (1 + s) / (2 * s) * m * B - m * lam / 2 * C =
        (m * (2 * (N : ℝ) - (N - 2 * s) * q)) * d / (4 * s) := by
      rw [mul_assoc m, ← c2]
      field_simp
      ring
    rw [e, hk1]
    unfold Φ
    rw [r4]
    have e2 : 2 * s * (q - 2) * d / (4 * s) = (q - 2) * d / 2 := by field_simp; ring
    rw [e2]
    linear_combination (1 / 2 : ℝ) * E1
  refine ⟨?_, ?_, hk, c4, ?_⟩
  · rw [r2]
    linear_combination (1 / 2 : ℝ) * (N * E1 - E2)
  · rw [r3]; exact c2
  · rw [c4]
    have : 0 ≤ (1 + s) / (2 * s) * m * B := by positivity
    have h2 : -m * lam / 2 * C = - (m * lam / 2 * C) := by ring
    linarith
