import OMAStatements.S_arxiv_2407_18678

-- Problem: Rationality of Seshadri constants on blow-ups of ruled surfaces
-- Upstream: formal-conjectures statements/arxiv-2407.18678.lean:0 (declaration OMA.S_arxiv_2407_18678.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_18678.main := by
  intro a r ha hr
  have hD : (0 : ℤ) < 4 * a - 1 := by linarith
  have hr0 : 0 ≤ 4 * r := le_trans (by positivity) hr
  have hq0 : 0 ≤ 4 * r / (4 * a - 1) := Int.ediv_nonneg hr0 hD.le
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (Q : ℤ) = 4 * r / (4 * a - 1) :=
    ⟨(4 * r / (4 * a - 1)).toNat, Int.toNat_of_nonneg hq0⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = 8 * a - 1 :=
    ⟨(8 * a - 1).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have h1 : (4 * r / (4 * a - 1)) * (4 * a - 1) ≤ 4 * r := Int.ediv_mul_le _ hD.ne'
  have h2 : 4 * r < (4 * r / (4 * a - 1) + 1) * (4 * a - 1) :=
    Int.lt_ediv_add_one_mul_self _ hD
  have h3 : (8 * a - 1) ^ 2 ≤ 4 * r / (4 * a - 1) :=
    Int.le_ediv_of_mul_le hD (by linarith)
  rw [← hQ] at h1 h2 h3
  obtain ⟨sn, hsn⟩ : ∃ sn : ℕ, sn = Nat.sqrt Q := ⟨_, rfl⟩
  have hs1 : sn ^ 2 ≤ Q := by rw [hsn]; exact Nat.sqrt_le' Q
  have hs2 : Q < (sn + 1) ^ 2 := by rw [hsn]; exact Nat.lt_succ_sqrt' Q
  have hs3 : m ≤ sn := by
    rw [hsn, Nat.le_sqrt']
    have : ((m : ℤ)) ^ 2 ≤ (Q : ℤ) := by rw [hm]; exact h3
    exact_mod_cast this
  have hs1' : (sn : ℤ) ^ 2 ≤ (Q : ℤ) := by exact_mod_cast hs1
  have hs2' : (Q : ℤ) + 1 ≤ ((sn : ℤ) + 1) ^ 2 := by exact_mod_cast hs2
  have hs3' : 8 * a - 1 ≤ (sn : ℤ) := by rw [← hm]; exact_mod_cast hs3
  have hpos : (0 : ℤ) < sn := by linarith
  refine ⟨sn, by exact_mod_cast hpos, ?_, ?_⟩
  · have key : (4 * a - 1) * (2 * (sn : ℤ) + 1) ≤ (sn : ℤ) ^ 2 := by
      nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hs3')]
    have h4 : 4 * r < 4 * a * (sn : ℤ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hs2' hD.le]
    have h5 : r < a * (sn : ℤ) ^ 2 := by linarith
    have h6 : r + 1 ≤ a * (sn : ℤ) ^ 2 := h5
    linarith
  · nlinarith [mul_le_mul_of_nonneg_right hs1' hD.le]
