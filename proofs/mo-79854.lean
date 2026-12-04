import OMAStatements.S_mo_79854

namespace OMA.Aux79854

theorem ent (N : ℕ) (hN : 0 < N) (D : ℝ) (hD : 0 ≤ D) (M : Matrix (Fin N) (Fin N) ℝ)
    (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i j, M i j ≤ D / N) :
    ∀ k : ℕ, ∀ i j, 0 ≤ (M ^ (k + 1)) i j ∧ (M ^ (k + 1)) i j ≤ D ^ (k + 1) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero => intro i j; simpa using ⟨h0 i j, h1 i j⟩
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l).1 (h0 l j)
    · calc ∑ l, (M ^ (k + 1)) i l * M l j ≤ ∑ _l : Fin N, D ^ (k + 1) / N * (D / N) :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul (ih i l).2 (h1 l j) (h0 l j) (by positivity)
        _ = D ^ (k + 1 + 1) / N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
            ring

theorem tr (N : ℕ) (hN : 0 < N) (D : ℝ) (hD : 0 ≤ D) (M : Matrix (Fin N) (Fin N) ℝ)
    (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i j, M i j ≤ D / N) (k : ℕ) :
    0 ≤ (M ^ (k + 1)).trace ∧ (M ^ (k + 1)).trace ≤ D ^ (k + 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h := ent N hN D hD M h0 h1 k
  rw [Matrix.trace]
  constructor
  · exact Finset.sum_nonneg fun i _ => (h i i).1
  · calc ∑ i, (M ^ (k + 1)).diag i ≤ ∑ _i : Fin N, D ^ (k + 1) / N :=
          Finset.sum_le_sum fun i _ => (h i i).2
      _ = D ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

end OMA.Aux79854

open MeasureTheory Filter OMA.Aux79854 OMA.S_mo_79854 in
theorem OMA.solution : type_of% @OMA.S_mo_79854.main := by
  intro X _ Ω _ μ _ sample D hD diam p _hint
  have hb : ∀ n : ℕ, ‖∫ ω, ((scaled (sample ω) (n+1))^(p+1)).trace / (n+1 : ℕ) ∂μ‖ ≤
      D ^ (p + 1) * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun ω => ((scaled (sample ω) (n+1))^(p+1)).trace / (n+1 : ℕ))
      (C := D ^ (p + 1) * (1 / ((n : ℝ) + 1))) (Filter.Eventually.of_forall (by
        intro ω
        have h := tr (n + 1) (Nat.succ_pos n) D hD (scaled (sample ω) (n + 1))
          (fun i j => div_nonneg dist_nonneg (by positivity))
          (fun i j => div_le_div_of_nonneg_right (diam _ _) (by positivity)) p
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h.1 hpos.le)]
        push_cast
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right h.2 (by positivity)))
    simpa using this
  apply squeeze_zero_norm hb
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (D ^ (p + 1))
  simpa using this
