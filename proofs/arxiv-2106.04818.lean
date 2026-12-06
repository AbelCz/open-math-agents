import OMAStatements.S_arxiv_2106_04818

-- Problem: Restrictions of characters in p-solvable groups
-- Upstream: formal-conjectures statements/arxiv-2106.04818.lean:0 (declaration OMA.S_arxiv_2106_04818.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2106_04818 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main := by
  intro F _ _ n ζ hq h1 h2 hord
  have hn2 : 2 ≤ n := by
    by_contra hlt
    push Not at hlt
    interval_cases n <;> simp at h1 h2 <;> omega
  have hchar : ringChar F ≠ 2 := by
    intro h
    have := (FiniteField.even_card_iff_char_two (F := F)).1 h
    omega
  have h2ne : (2:F) ≠ 0 := Ring.two_ne_zero hchar
  have hne : (1:F) ≠ -1 := by
    intro h
    apply h2ne
    linear_combination h
  have hζm : ζ ^ (2 ^ (n - 1)) = -1 := by
    have hsq : (ζ ^ (2 ^ (n - 1))) * (ζ ^ (2 ^ (n - 1))) = 1 := by
      rw [← pow_add, ← two_mul, ← pow_succ' 2 (n - 1), Nat.sub_add_cancel (by omega), ← hord]
      exact pow_orderOf_eq_one ζ
    have hn1 : ζ ^ (2 ^ (n - 1)) ≠ 1 := by
      apply pow_ne_one_of_lt_orderOf (by positivity)
      rw [hord]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    rcases mul_self_eq_one_iff.1 hsq with h | h
    · exact absurd h hn1
    · exact h
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, zero_pow (by positivity)] at hζm
    have : (1:F) = 0 := by linear_combination hζm
    exact one_ne_zero this
  have hxpow : ∀ m : ℕ, xm ζ ^ m = !![ζ ^ m, 0; 0, 1] := by
    intro m
    induction m with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;> simp [xm, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  -- s = x z
  have hs : xm ζ * zm = !![0, ζ; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [xm, zm, Matrix.mul_apply, Fin.sum_univ_two]
  have hs2 : (xm ζ * zm) ^ 2 = ζ • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [hs, pow_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hspow : ∀ m : ℕ, (xm ζ * zm) ^ (2 * m) = ζ ^ m • (1 : Matrix (Fin 2) (Fin 2) F) := by
    intro m
    rw [pow_mul, hs2, smul_pow, one_pow]
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hsn : (xm ζ * zm) ^ (2 ^ n) = (-1 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [h2n, hspow, hζm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    have : xm ζ * ym ζ = ζ • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [xm, ym, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  · obtain ⟨hh, hh2⟩ : ∃ hh : F, (2:F) * hh = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2ne⟩
    let A : Matrix (Fin 2) (Fin 2) F := !![hh, -hh; hh, hh]
    let B : Matrix (Fin 2) (Fin 2) F := !![1, 1; -1, 1]
    have hAB : A * B = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination hh2 | linear_combination (-1 : F) * hh2 | linear_combination (2:F) * hh2 | linear_combination (-2:F) * hh2
    have hBA : B * A = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination hh2 | linear_combination (-1 : F) * hh2 | linear_combination (2:F) * hh2 | linear_combination (-2:F) * hh2
    refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
    show A * zm * B = xm ζ ^ (2 ^ (n - 1))
    rw [hxpow, hζm]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, zm, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination hh2 | linear_combination (-1 : F) * hh2 | linear_combination (2:F) * hh2 | linear_combination (-2:F) * hh2
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime_pow
    · rw [hsn]
      intro h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
      simp at this
      exact hne this.symm
    · have hz1 : ζ ^ (2 ^ n) = 1 := by rw [← hord]; exact pow_orderOf_eq_one ζ
      rw [pow_succ', hspow, hz1, one_smul]
  · rw [pow_succ, hsn]
    simp
  · let D : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, -1]
    have hDD : D * D = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨⟨D, D, hDD, hDD⟩, ?_⟩
    show D * (xm ζ * zm) * D = -(xm ζ * zm)
    rw [hs]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two]
