import OMAStatements.S_arxiv_2207_03685

open OMA.S_arxiv_2207_03685 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685.main := by
  intro r hr μ hsum hint
  have : NeZero r := ⟨by omega⟩
  have hr0 : (r : ℚ) ≠ 0 := by
    have : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
    exact this.ne'
  choose a ha using hint 0
  set c : ℤ := ∑ j, a j with hc
  have hc0 : (r : ℚ) * μ 0 = c := by
    have h1 : ∑ j : Fin r, (μ 0 - μ j) = ∑ j : Fin r, (a j : ℚ) := Finset.sum_congr rfl (fun j _ => ha j)
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_zero] at h1
    rw [h1, hc]
    push_cast
    rfl
  have hrZ : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
  have hm0 : 0 ≤ c % (r : ℤ) := Int.emod_nonneg _ hrZ.ne'
  have hm1 : c % (r : ℤ) < r := Int.emod_lt_of_pos _ hrZ
  set c' : ℕ := (c % (r : ℤ)).toNat with hc'
  have hc'Z : (c' : ℤ) = c % (r : ℤ) := Int.toNat_of_nonneg hm0
  have hc'lt : c' < r := by
    have : (c' : ℤ) < r := by rw [hc'Z]; exact hm1
    exact_mod_cast this
  set cF : Fin r := ⟨c', hc'lt⟩ with hcF
  set σ : Equiv.Perm (Fin r) := Equiv.addRight cF with hσ
  have hσv : ∀ i : Fin r, ((σ i).val : ℕ) = (i.val + c') % r := by
    intro i
    simp [hσ, hcF, Fin.val_add]
  have hcQ : (c : ℚ) = (r : ℚ) * ((c / (r : ℤ) : ℤ) : ℚ) + (c' : ℚ) := by
    have h := Int.mul_ediv_add_emod c (r : ℤ)
    rw [← hc'Z] at h
    have h2 : ((c : ℤ) : ℚ) = (((r : ℤ) * (c / (r : ℤ)) + (c' : ℤ) : ℤ) : ℚ) := by rw [h]
    push_cast at h2
    exact h2
  have heq : ∀ i : Fin r, (r : ℚ) * μ i - weylVector r i + weylVector r (σ i) =
      r * ((c / (r : ℤ) - a i + (((i.val + c') / r : ℕ) : ℤ) : ℤ) : ℚ) := by
    intro i
    have h1 : (r : ℚ) * μ i = c - r * a i := by
      have := ha i
      have h : μ i = μ 0 - a i := by linarith
      rw [h, mul_sub, hc0]
    have h2 : (r : ℚ) * (((i.val + c') / r : ℕ) : ℚ) + ((σ i).val : ℚ) = (i.val : ℚ) + c' := by
      have h := Nat.div_add_mod (i.val + c') r
      rw [← hσv i] at h
      have h' : ((r * ((i.val + c') / r) + (σ i).val : ℕ) : ℚ) = ((i.val + c' : ℕ) : ℚ) := by rw [h]
      push_cast at h'
      exact h'
    unfold weylVector
    generalize (i.val + c') / r = D at h2 ⊢
    generalize c / (r : ℤ) = Q at hcQ ⊢
    push_cast
    linear_combination h1 + hcQ - h2
  refine ⟨σ.symm, fun i => c / (r : ℤ) - a i + (((i.val + c') / r : ℕ) : ℤ), ?_, ?_⟩
  · have hs : ∑ i : Fin r, ((r : ℚ) * μ i - weylVector r i + weylVector r (σ i)) = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
        Equiv.sum_comp σ (weylVector r)]
      ring
    rw [Finset.sum_congr rfl (fun i _ => heq i), ← Finset.mul_sum] at hs
    have hs2 := (mul_eq_zero.mp hs).resolve_left hr0
    have hs3 : ((∑ i : Fin r, (c / (r : ℤ) - a i + (((i.val + c') / r : ℕ) : ℤ)) : ℤ) : ℚ) = 0 := by
      push_cast
      push_cast at hs2
      exact hs2
    exact_mod_cast hs3
  · intro i
    rw [Equiv.symm_symm]
    exact heq i
