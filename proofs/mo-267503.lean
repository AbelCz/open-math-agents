import OMAStatements.S_mo_267503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267503.main := by
  constructor
  · have h := (summable_nat_add_iff (f := fun n : ℕ => (1 / (n : ℝ)) ^ 2) 1).2
      (by simpa using (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num))
    simpa using h
  · intro h
    have ht := h.tendsto_atTop_zero
    have hev : ∀ᶠ n : ℕ in Filter.atTop, ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 < 1 / 4 :=
      ht.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    have h1 := hN (N + 1) (Nat.le_succ N)
    have hpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h2 : (1 : ℝ) / 2 ≤ ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast; linarith
    have h3 : (1 / 4 : ℝ) ≤ (((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
      nlinarith
    linarith
