import OMAStatements.S_arxiv_2309_09918

-- Problem: Boundary slopes (nearly) bound exceptional slopes
-- Upstream: formal-conjectures statements/arxiv-2309.09918.lean:0 (declaration OMA.S_arxiv_2309_09918.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2309_09918 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09918.main := by
  intro w v u h
  have conv : ∀ (a b : ℤ) (l : List ℤ) (N D : ℚ), cf (b :: l) = N / D → N ≠ 0 → D ≠ 0 →
      cf (a :: b :: l) = ((a : ℚ) * N + D) / N := by
    intro a b l N D hh hN hD
    have e : cf (a :: b :: l) = (a : ℚ) + 1 / cf (b :: l) := rfl
    rw [e, hh]
    field_simp
  have par : ∀ a b : ℤ, a * (2 * b) + 1 ≠ 0 := by
    intro a b hh
    have : (2 : ℤ) ∣ 1 := ⟨-(a * b), by linarith⟩
    omega
  have hcase : (w = 1 ∧ u = -1) ∨ (2 ≤ w ∧ (2 ≤ u ∨ u ≤ -2)) := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨h1, h2⟩
    · right
      refine ⟨h1, ?_⟩
      rcases abs_cases u with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h2 <;> omega
  have hu0 : u ≠ 0 := by omega
  clear h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv hu
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    have Le0 : cf [2*u] = ((2*u : ℤ) : ℚ) / 1 := by simp [cf]
    have LhN0 : ((2*u : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : (2*u : ℤ) ≠ 0)
    have LhD0 : (1:ℚ) ≠ 0 := one_ne_zero
    have Le1 : cf [1, 2*u] = (((1 : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) / ((2*u : ℤ) : ℚ) := conv 1 (2*u) [] ((2*u : ℤ) : ℚ) 1 Le0 LhN0 LhD0
    have LhN1 : (((1 : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ≠ 0 := by exact_mod_cast par _ _
    have LhD1 : (((2*u : ℤ) : ℚ):ℚ) ≠ 0 := LhN0
    have Le2 : cf [2*w, 1, 2*u] = (((2*w : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) + ((2*u : ℤ) : ℚ)) / (((1 : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) := conv (2*w) 1 [2*u] (((1 : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ((2*u : ℤ) : ℚ) Le1 LhN1 LhD1
    have Re0 : cf [-2*u-1] = ((-2*u-1 : ℤ) : ℚ) / 1 := by simp [cf]
    have RpN0 : (0:ℚ) < ((-2*u-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < -2*u-1)
    have RpD0 : (0:ℚ) < 1 := one_pos
    have Re1 : cf [2*w+1, -2*u-1] = (((2*w+1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) / ((-2*u-1 : ℤ) : ℚ) := conv (2*w+1) (-2*u-1) [] ((-2*u-1 : ℤ) : ℚ) 1 Re0 RpN0.ne' RpD0.ne'
    have Ra1 : (0:ℚ) < ((2*w+1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2*w+1)
    have RpN1 : (0:ℚ) < (((2*w+1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) := add_pos (mul_pos Ra1 RpN0) RpD0
    have RpD1 : (0:ℚ) < ((-2*u-1 : ℤ) : ℚ) := RpN0
    · rw [Le2, Re1, div_eq_div_iff LhN1 (RpN0.ne')]
      push_cast
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    subst hu
    have hw1 : w = 1 := by omega
    subst hw1
    refine ⟨?_, ?_⟩
    have Le0 : cf [2*(-1)] = ((2*(-1) : ℤ) : ℚ) / 1 := by simp [cf]
    have LhN0 : ((2*(-1) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : (2*(-1) : ℤ) ≠ 0)
    have LhD0 : (1:ℚ) ≠ 0 := one_ne_zero
    have Le1 : cf [v, 2*(-1)] = (((v : ℤ) : ℚ) * ((2*(-1) : ℤ) : ℚ) + 1) / ((2*(-1) : ℤ) : ℚ) := conv v (2*(-1)) [] ((2*(-1) : ℤ) : ℚ) 1 Le0 LhN0 LhD0
    have LhN1 : (((v : ℤ) : ℚ) * ((2*(-1) : ℤ) : ℚ) + 1) ≠ 0 := by exact_mod_cast par _ _
    have LhD1 : (((2*(-1) : ℤ) : ℚ):ℚ) ≠ 0 := LhN0
    have Le2 : cf [2*1, v, 2*(-1)] = (((2*1 : ℤ) : ℚ) * (((v : ℤ) : ℚ) * ((2*(-1) : ℤ) : ℚ) + 1) + ((2*(-1) : ℤ) : ℚ)) / (((v : ℤ) : ℚ) * ((2*(-1) : ℤ) : ℚ) + 1) := conv (2*1) v [2*(-1)] (((v : ℤ) : ℚ) * ((2*(-1) : ℤ) : ℚ) + 1) ((2*(-1) : ℤ) : ℚ) Le1 LhN1 LhD1
    have Re0 : cf [2] = ((2 : ℤ) : ℚ) / 1 := by simp [cf]
    have RpN0 : (0:ℚ) < ((2 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2)
    have RpD0 : (0:ℚ) < 1 := one_pos
    have Re1 : cf [v-1, 2] = (((v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) / ((2 : ℤ) : ℚ) := conv (v-1) 2 [] ((2 : ℤ) : ℚ) 1 Re0 RpN0.ne' RpD0.ne'
    have Ra1 : (0:ℚ) < ((v-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < v-1)
    have RpN1 : (0:ℚ) < (((v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) := add_pos (mul_pos Ra1 RpN0) RpD0
    have RpD1 : (0:ℚ) < ((2 : ℤ) : ℚ) := RpN0
    have Re2 : cf [2, v-1, 2] = (((2 : ℤ) : ℚ) * (((v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) + ((2 : ℤ) : ℚ)) / (((v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) := conv 2 (v-1) [2] (((v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) ((2 : ℤ) : ℚ) Re1 RpN1.ne' RpD1.ne'
    have Ra2 : (0:ℚ) < ((2 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2)
    have RpN2 : (0:ℚ) < (((2 : ℤ) : ℚ) * (((v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) + ((2 : ℤ) : ℚ)) := add_pos (mul_pos Ra2 RpN1) RpD1
    have RpD2 : (0:ℚ) < (((v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) := RpN1
    · rw [Le2, Re2, div_eq_div_iff LhN1 (RpN1.ne')]
      push_cast
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    refine ⟨?_, ?_⟩
    have Le0 : cf [2*u] = ((2*u : ℤ) : ℚ) / 1 := by simp [cf]
    have LhN0 : ((2*u : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : (2*u : ℤ) ≠ 0)
    have LhD0 : (1:ℚ) ≠ 0 := one_ne_zero
    have Le1 : cf [v, 2*u] = (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) / ((2*u : ℤ) : ℚ) := conv v (2*u) [] ((2*u : ℤ) : ℚ) 1 Le0 LhN0 LhD0
    have LhN1 : (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ≠ 0 := by exact_mod_cast par _ _
    have LhD1 : (((2*u : ℤ) : ℚ):ℚ) ≠ 0 := LhN0
    have Le2 : cf [2*w, v, 2*u] = (((2*w : ℤ) : ℚ) * (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) + ((2*u : ℤ) : ℚ)) / (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) := conv (2*w) v [2*u] (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ((2*u : ℤ) : ℚ) Le1 LhN1 LhD1
    have Re0 : cf [-2*u-1] = ((-2*u-1 : ℤ) : ℚ) / 1 := by simp [cf]
    have RpN0 : (0:ℚ) < ((-2*u-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < -2*u-1)
    have RpD0 : (0:ℚ) < 1 := one_pos
    have Re1 : cf [1, -2*u-1] = (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) / ((-2*u-1 : ℤ) : ℚ) := conv 1 (-2*u-1) [] ((-2*u-1 : ℤ) : ℚ) 1 Re0 RpN0.ne' RpD0.ne'
    have Ra1 : (0:ℚ) < ((1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 1)
    have RpN1 : (0:ℚ) < (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) := add_pos (mul_pos Ra1 RpN0) RpD0
    have RpD1 : (0:ℚ) < ((-2*u-1 : ℤ) : ℚ) := RpN0
    have Re2 : cf [v-1, 1, -2*u-1] = (((v-1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) + ((-2*u-1 : ℤ) : ℚ)) / (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) := conv (v-1) 1 [-2*u-1] (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) ((-2*u-1 : ℤ) : ℚ) Re1 RpN1.ne' RpD1.ne'
    have Ra2 : (0:ℚ) < ((v-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < v-1)
    have RpN2 : (0:ℚ) < (((v-1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) + ((-2*u-1 : ℤ) : ℚ)) := add_pos (mul_pos Ra2 RpN1) RpD1
    have RpD2 : (0:ℚ) < (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) := RpN1
    have Re3 : cf [2*w, v-1, 1, -2*u-1] = (((2*w : ℤ) : ℚ) * (((v-1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) + ((-2*u-1 : ℤ) : ℚ)) + (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1)) / (((v-1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) + ((-2*u-1 : ℤ) : ℚ)) := conv (2*w) (v-1) [1, -2*u-1] (((v-1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) + ((-2*u-1 : ℤ) : ℚ)) (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) Re2 RpN2.ne' RpD2.ne'
    have Ra3 : (0:ℚ) < ((2*w : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2*w)
    have RpN3 : (0:ℚ) < (((2*w : ℤ) : ℚ) * (((v-1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) + ((-2*u-1 : ℤ) : ℚ)) + (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1)) := add_pos (mul_pos Ra3 RpN2) RpD2
    have RpD3 : (0:ℚ) < (((v-1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((-2*u-1 : ℤ) : ℚ) + 1) + ((-2*u-1 : ℤ) : ℚ)) := RpN2
    · rw [Le2, Re3, div_eq_div_iff LhN1 (RpN2.ne')]
      push_cast
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    have Le0 : cf [2*u] = ((2*u : ℤ) : ℚ) / 1 := by simp [cf]
    have LhN0 : ((2*u : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : (2*u : ℤ) ≠ 0)
    have LhD0 : (1:ℚ) ≠ 0 := one_ne_zero
    have Le1 : cf [(-1), 2*u] = ((((-1) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) / ((2*u : ℤ) : ℚ) := conv ((-1)) (2*u) [] ((2*u : ℤ) : ℚ) 1 Le0 LhN0 LhD0
    have LhN1 : ((((-1) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ≠ 0 := by exact_mod_cast par _ _
    have LhD1 : (((2*u : ℤ) : ℚ):ℚ) ≠ 0 := LhN0
    have Le2 : cf [2*w, (-1), 2*u] = (((2*w : ℤ) : ℚ) * ((((-1) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) + ((2*u : ℤ) : ℚ)) / ((((-1) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) := conv (2*w) ((-1)) [2*u] ((((-1) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ((2*u : ℤ) : ℚ) Le1 LhN1 LhD1
    have Re0 : cf [2*u-2] = ((2*u-2 : ℤ) : ℚ) / 1 := by simp [cf]
    have RpN0 : (0:ℚ) < ((2*u-2 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2*u-2)
    have RpD0 : (0:ℚ) < 1 := one_pos
    have Re1 : cf [1, 2*u-2] = (((1 : ℤ) : ℚ) * ((2*u-2 : ℤ) : ℚ) + 1) / ((2*u-2 : ℤ) : ℚ) := conv 1 (2*u-2) [] ((2*u-2 : ℤ) : ℚ) 1 Re0 RpN0.ne' RpD0.ne'
    have Ra1 : (0:ℚ) < ((1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 1)
    have RpN1 : (0:ℚ) < (((1 : ℤ) : ℚ) * ((2*u-2 : ℤ) : ℚ) + 1) := add_pos (mul_pos Ra1 RpN0) RpD0
    have RpD1 : (0:ℚ) < ((2*u-2 : ℤ) : ℚ) := RpN0
    have Re2 : cf [2*w-2, 1, 2*u-2] = (((2*w-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-2 : ℤ) : ℚ) + 1) + ((2*u-2 : ℤ) : ℚ)) / (((1 : ℤ) : ℚ) * ((2*u-2 : ℤ) : ℚ) + 1) := conv (2*w-2) 1 [2*u-2] (((1 : ℤ) : ℚ) * ((2*u-2 : ℤ) : ℚ) + 1) ((2*u-2 : ℤ) : ℚ) Re1 RpN1.ne' RpD1.ne'
    have Ra2 : (0:ℚ) < ((2*w-2 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2*w-2)
    have RpN2 : (0:ℚ) < (((2*w-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-2 : ℤ) : ℚ) + 1) + ((2*u-2 : ℤ) : ℚ)) := add_pos (mul_pos Ra2 RpN1) RpD1
    have RpD2 : (0:ℚ) < (((1 : ℤ) : ℚ) * ((2*u-2 : ℤ) : ℚ) + 1) := RpN1
    · rw [Le2, Re2, div_eq_div_iff LhN1 (RpN1.ne')]
      push_cast
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    have Le0 : cf [2*u] = ((2*u : ℤ) : ℚ) / 1 := by simp [cf]
    have LhN0 : ((2*u : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : (2*u : ℤ) ≠ 0)
    have LhD0 : (1:ℚ) ≠ 0 := one_ne_zero
    have Le1 : cf [(-2), 2*u] = ((((-2) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) / ((2*u : ℤ) : ℚ) := conv ((-2)) (2*u) [] ((2*u : ℤ) : ℚ) 1 Le0 LhN0 LhD0
    have LhN1 : ((((-2) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ≠ 0 := by exact_mod_cast par _ _
    have LhD1 : (((2*u : ℤ) : ℚ):ℚ) ≠ 0 := LhN0
    have Le2 : cf [2*w, (-2), 2*u] = (((2*w : ℤ) : ℚ) * ((((-2) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) + ((2*u : ℤ) : ℚ)) / ((((-2) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) := conv (2*w) ((-2)) [2*u] ((((-2) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ((2*u : ℤ) : ℚ) Le1 LhN1 LhD1
    have Re0 : cf [2*u-1] = ((2*u-1 : ℤ) : ℚ) / 1 := by simp [cf]
    have RpN0 : (0:ℚ) < ((2*u-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2*u-1)
    have RpD0 : (0:ℚ) < 1 := one_pos
    have Re1 : cf [2, 2*u-1] = (((2 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) / ((2*u-1 : ℤ) : ℚ) := conv 2 (2*u-1) [] ((2*u-1 : ℤ) : ℚ) 1 Re0 RpN0.ne' RpD0.ne'
    have Ra1 : (0:ℚ) < ((2 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2)
    have RpN1 : (0:ℚ) < (((2 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) := add_pos (mul_pos Ra1 RpN0) RpD0
    have RpD1 : (0:ℚ) < ((2*u-1 : ℤ) : ℚ) := RpN0
    have Re2 : cf [2*w-1, 2, 2*u-1] = (((2*w-1 : ℤ) : ℚ) * (((2 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) / (((2 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) := conv (2*w-1) 2 [2*u-1] (((2 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) ((2*u-1 : ℤ) : ℚ) Re1 RpN1.ne' RpD1.ne'
    have Ra2 : (0:ℚ) < ((2*w-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2*w-1)
    have RpN2 : (0:ℚ) < (((2*w-1 : ℤ) : ℚ) * (((2 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) := add_pos (mul_pos Ra2 RpN1) RpD1
    have RpD2 : (0:ℚ) < (((2 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) := RpN1
    · rw [Le2, Re2, div_eq_div_iff LhN1 (RpN1.ne')]
      push_cast
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    refine ⟨?_, ?_⟩
    have Le0 : cf [2*u] = ((2*u : ℤ) : ℚ) / 1 := by simp [cf]
    have LhN0 : ((2*u : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : (2*u : ℤ) ≠ 0)
    have LhD0 : (1:ℚ) ≠ 0 := one_ne_zero
    have Le1 : cf [v, 2*u] = (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) / ((2*u : ℤ) : ℚ) := conv v (2*u) [] ((2*u : ℤ) : ℚ) 1 Le0 LhN0 LhD0
    have LhN1 : (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ≠ 0 := by exact_mod_cast par _ _
    have LhD1 : (((2*u : ℤ) : ℚ):ℚ) ≠ 0 := LhN0
    have Le2 : cf [2*w, v, 2*u] = (((2*w : ℤ) : ℚ) * (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) + ((2*u : ℤ) : ℚ)) / (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) := conv (2*w) v [2*u] (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ((2*u : ℤ) : ℚ) Le1 LhN1 LhD1
    have Re0 : cf [2*u-1] = ((2*u-1 : ℤ) : ℚ) / 1 := by simp [cf]
    have RpN0 : (0:ℚ) < ((2*u-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2*u-1)
    have RpD0 : (0:ℚ) < 1 := one_pos
    have Re1 : cf [1, 2*u-1] = (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) / ((2*u-1 : ℤ) : ℚ) := conv 1 (2*u-1) [] ((2*u-1 : ℤ) : ℚ) 1 Re0 RpN0.ne' RpD0.ne'
    have Ra1 : (0:ℚ) < ((1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 1)
    have RpN1 : (0:ℚ) < (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) := add_pos (mul_pos Ra1 RpN0) RpD0
    have RpD1 : (0:ℚ) < ((2*u-1 : ℤ) : ℚ) := RpN0
    have Re2 : cf [-v-2, 1, 2*u-1] = (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) / (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) := conv (-v-2) 1 [2*u-1] (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) ((2*u-1 : ℤ) : ℚ) Re1 RpN1.ne' RpD1.ne'
    have Ra2 : (0:ℚ) < ((-v-2 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < -v-2)
    have RpN2 : (0:ℚ) < (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) := add_pos (mul_pos Ra2 RpN1) RpD1
    have RpD2 : (0:ℚ) < (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) := RpN1
    have Re3 : cf [1, -v-2, 1, 2*u-1] = (((1 : ℤ) : ℚ) * (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) + (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1)) / (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) := conv 1 (-v-2) [1, 2*u-1] (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) Re2 RpN2.ne' RpD2.ne'
    have Ra3 : (0:ℚ) < ((1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 1)
    have RpN3 : (0:ℚ) < (((1 : ℤ) : ℚ) * (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) + (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1)) := add_pos (mul_pos Ra3 RpN2) RpD2
    have RpD3 : (0:ℚ) < (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) := RpN2
    have Re4 : cf [2*w-1, 1, -v-2, 1, 2*u-1] = (((2*w-1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) + (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1)) + (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ))) / (((1 : ℤ) : ℚ) * (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) + (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1)) := conv (2*w-1) 1 [-v-2, 1, 2*u-1] (((1 : ℤ) : ℚ) * (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) + (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1)) (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) Re3 RpN3.ne' RpD3.ne'
    have Ra4 : (0:ℚ) < ((2*w-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2*w-1)
    have RpN4 : (0:ℚ) < (((2*w-1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) + (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1)) + (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ))) := add_pos (mul_pos Ra4 RpN3) RpD3
    have RpD4 : (0:ℚ) < (((1 : ℤ) : ℚ) * (((-v-2 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1) + ((2*u-1 : ℤ) : ℚ)) + (((1 : ℤ) : ℚ) * ((2*u-1 : ℤ) : ℚ) + 1)) := RpN3
    · rw [Le2, Re4, div_eq_div_iff LhN1 (RpN3.ne')]
      push_cast
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    have Le0 : cf [2*u] = ((2*u : ℤ) : ℚ) / 1 := by simp [cf]
    have LhN0 : ((2*u : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : (2*u : ℤ) ≠ 0)
    have LhD0 : (1:ℚ) ≠ 0 := one_ne_zero
    have Le1 : cf [(-1), 2*u] = ((((-1) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) / ((2*u : ℤ) : ℚ) := conv ((-1)) (2*u) [] ((2*u : ℤ) : ℚ) 1 Le0 LhN0 LhD0
    have LhN1 : ((((-1) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ≠ 0 := by exact_mod_cast par _ _
    have LhD1 : (((2*u : ℤ) : ℚ):ℚ) ≠ 0 := LhN0
    have Le2 : cf [2*w, (-1), 2*u] = (((2*w : ℤ) : ℚ) * ((((-1) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) + ((2*u : ℤ) : ℚ)) / ((((-1) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) := conv (2*w) ((-1)) [2*u] ((((-1) : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ((2*u : ℤ) : ℚ) Le1 LhN1 LhD1
    have Re0 : cf [-2*u+1] = ((-2*u+1 : ℤ) : ℚ) / 1 := by simp [cf]
    have RpN0 : (0:ℚ) < ((-2*u+1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < -2*u+1)
    have RpD0 : (0:ℚ) < 1 := one_pos
    have Re1 : cf [2*w-1, -2*u+1] = (((2*w-1 : ℤ) : ℚ) * ((-2*u+1 : ℤ) : ℚ) + 1) / ((-2*u+1 : ℤ) : ℚ) := conv (2*w-1) (-2*u+1) [] ((-2*u+1 : ℤ) : ℚ) 1 Re0 RpN0.ne' RpD0.ne'
    have Ra1 : (0:ℚ) < ((2*w-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2*w-1)
    have RpN1 : (0:ℚ) < (((2*w-1 : ℤ) : ℚ) * ((-2*u+1 : ℤ) : ℚ) + 1) := add_pos (mul_pos Ra1 RpN0) RpD0
    have RpD1 : (0:ℚ) < ((-2*u+1 : ℤ) : ℚ) := RpN0
    · rw [Le2, Re1, div_eq_div_iff LhN1 (RpN0.ne')]
      push_cast
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    subst hu
    have hw1 : w = 1 := by omega
    subst hw1
    refine ⟨?_, ?_⟩
    have Le0 : cf [2*(-1)] = ((2*(-1) : ℤ) : ℚ) / 1 := by simp [cf]
    have LhN0 : ((2*(-1) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : (2*(-1) : ℤ) ≠ 0)
    have LhD0 : (1:ℚ) ≠ 0 := one_ne_zero
    have Le1 : cf [v, 2*(-1)] = (((v : ℤ) : ℚ) * ((2*(-1) : ℤ) : ℚ) + 1) / ((2*(-1) : ℤ) : ℚ) := conv v (2*(-1)) [] ((2*(-1) : ℤ) : ℚ) 1 Le0 LhN0 LhD0
    have LhN1 : (((v : ℤ) : ℚ) * ((2*(-1) : ℤ) : ℚ) + 1) ≠ 0 := by exact_mod_cast par _ _
    have LhD1 : (((2*(-1) : ℤ) : ℚ):ℚ) ≠ 0 := LhN0
    have Le2 : cf [2*1, v, 2*(-1)] = (((2*1 : ℤ) : ℚ) * (((v : ℤ) : ℚ) * ((2*(-1) : ℤ) : ℚ) + 1) + ((2*(-1) : ℤ) : ℚ)) / (((v : ℤ) : ℚ) * ((2*(-1) : ℤ) : ℚ) + 1) := conv (2*1) v [2*(-1)] (((v : ℤ) : ℚ) * ((2*(-1) : ℤ) : ℚ) + 1) ((2*(-1) : ℤ) : ℚ) Le1 LhN1 LhD1
    have Re0 : cf [2] = ((2 : ℤ) : ℚ) / 1 := by simp [cf]
    have RpN0 : (0:ℚ) < ((2 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2)
    have RpD0 : (0:ℚ) < 1 := one_pos
    have Re1 : cf [-v-1, 2] = (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) / ((2 : ℤ) : ℚ) := conv (-v-1) 2 [] ((2 : ℤ) : ℚ) 1 Re0 RpN0.ne' RpD0.ne'
    have Ra1 : (0:ℚ) < ((-v-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < -v-1)
    have RpN1 : (0:ℚ) < (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) := add_pos (mul_pos Ra1 RpN0) RpD0
    have RpD1 : (0:ℚ) < ((2 : ℤ) : ℚ) := RpN0
    have Re2 : cf [1, -v-1, 2] = (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) + ((2 : ℤ) : ℚ)) / (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) := conv 1 (-v-1) [2] (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) ((2 : ℤ) : ℚ) Re1 RpN1.ne' RpD1.ne'
    have Ra2 : (0:ℚ) < ((1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 1)
    have RpN2 : (0:ℚ) < (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) + ((2 : ℤ) : ℚ)) := add_pos (mul_pos Ra2 RpN1) RpD1
    have RpD2 : (0:ℚ) < (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) := RpN1
    have Re3 : cf [1, 1, -v-1, 2] = (((1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) + ((2 : ℤ) : ℚ)) + (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1)) / (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) + ((2 : ℤ) : ℚ)) := conv 1 1 [-v-1, 2] (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) + ((2 : ℤ) : ℚ)) (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) Re2 RpN2.ne' RpD2.ne'
    have Ra3 : (0:ℚ) < ((1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 1)
    have RpN3 : (0:ℚ) < (((1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) + ((2 : ℤ) : ℚ)) + (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1)) := add_pos (mul_pos Ra3 RpN2) RpD2
    have RpD3 : (0:ℚ) < (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((2 : ℤ) : ℚ) + 1) + ((2 : ℤ) : ℚ)) := RpN2
    · rw [Le2, Re3, div_eq_div_iff LhN1 (RpN2.ne')]
      push_cast
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    refine ⟨?_, ?_⟩
    have Le0 : cf [2*u] = ((2*u : ℤ) : ℚ) / 1 := by simp [cf]
    have LhN0 : ((2*u : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : (2*u : ℤ) ≠ 0)
    have LhD0 : (1:ℚ) ≠ 0 := one_ne_zero
    have Le1 : cf [v, 2*u] = (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) / ((2*u : ℤ) : ℚ) := conv v (2*u) [] ((2*u : ℤ) : ℚ) 1 Le0 LhN0 LhD0
    have LhN1 : (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ≠ 0 := by exact_mod_cast par _ _
    have LhD1 : (((2*u : ℤ) : ℚ):ℚ) ≠ 0 := LhN0
    have Le2 : cf [2*w, v, 2*u] = (((2*w : ℤ) : ℚ) * (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) + ((2*u : ℤ) : ℚ)) / (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) := conv (2*w) v [2*u] (((v : ℤ) : ℚ) * ((2*u : ℤ) : ℚ) + 1) ((2*u : ℤ) : ℚ) Le1 LhN1 LhD1
    have Re0 : cf [-2*u] = ((-2*u : ℤ) : ℚ) / 1 := by simp [cf]
    have RpN0 : (0:ℚ) < ((-2*u : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < -2*u)
    have RpD0 : (0:ℚ) < 1 := one_pos
    have Re1 : cf [-v-1, -2*u] = (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) / ((-2*u : ℤ) : ℚ) := conv (-v-1) (-2*u) [] ((-2*u : ℤ) : ℚ) 1 Re0 RpN0.ne' RpD0.ne'
    have Ra1 : (0:ℚ) < ((-v-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < -v-1)
    have RpN1 : (0:ℚ) < (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) := add_pos (mul_pos Ra1 RpN0) RpD0
    have RpD1 : (0:ℚ) < ((-2*u : ℤ) : ℚ) := RpN0
    have Re2 : cf [1, -v-1, -2*u] = (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) + ((-2*u : ℤ) : ℚ)) / (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) := conv 1 (-v-1) [-2*u] (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) ((-2*u : ℤ) : ℚ) Re1 RpN1.ne' RpD1.ne'
    have Ra2 : (0:ℚ) < ((1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 1)
    have RpN2 : (0:ℚ) < (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) + ((-2*u : ℤ) : ℚ)) := add_pos (mul_pos Ra2 RpN1) RpD1
    have RpD2 : (0:ℚ) < (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) := RpN1
    have Re3 : cf [2*w-1, 1, -v-1, -2*u] = (((2*w-1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) + ((-2*u : ℤ) : ℚ)) + (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1)) / (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) + ((-2*u : ℤ) : ℚ)) := conv (2*w-1) 1 [-v-1, -2*u] (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) + ((-2*u : ℤ) : ℚ)) (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) Re2 RpN2.ne' RpD2.ne'
    have Ra3 : (0:ℚ) < ((2*w-1 : ℤ) : ℚ) := by exact_mod_cast (by omega : (0:ℤ) < 2*w-1)
    have RpN3 : (0:ℚ) < (((2*w-1 : ℤ) : ℚ) * (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) + ((-2*u : ℤ) : ℚ)) + (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1)) := add_pos (mul_pos Ra3 RpN2) RpD2
    have RpD3 : (0:ℚ) < (((1 : ℤ) : ℚ) * (((-v-1 : ℤ) : ℚ) * ((-2*u : ℤ) : ℚ) + 1) + ((-2*u : ℤ) : ℚ)) := RpN2
    · rw [Le2, Re3, div_eq_div_iff LhN1 (RpN2.ne')]
      push_cast
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega


