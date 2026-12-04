import OMAStatements.S_arxiv_2112_04451

namespace Fab4T
open OMA.S_arxiv_2112_04451

theorem sum_eq (d : List Bool → ℝ) (hm : IsMartingale d) (n : ℕ) :
    ∀ σ : List Bool, ∑ τ : Fin n → Bool, d (σ ++ List.ofFn τ) = 2 ^ n * d σ := by
  induction n with
  | zero =>
    intro σ
    simp
  | succ n ih =>
    intro σ
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)), Fintype.sum_prod_type,
      Fintype.sum_bool]
    have h1 : ∀ b : Bool, ∑ τ : Fin n → Bool,
        d (σ ++ List.ofFn ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) (b, τ)))
        = 2 ^ n * d (σ ++ [b]) := by
      intro b
      rw [← ih (σ ++ [b])]
      apply Finset.sum_congr rfl
      intro τ _
      congr 1
      show σ ++ List.ofFn (Fin.cons b τ : Fin (n + 1) → Bool) = σ ++ [b] ++ List.ofFn τ
      rw [List.ofFn_cons, List.append_assoc]
      rfl
    rw [h1 true, h1 false]
    have := hm.2 σ
    calc 2 ^ n * d (σ ++ [true]) + 2 ^ n * d (σ ++ [false])
        = 2 ^ n * (d (σ ++ [false]) + d (σ ++ [true])) := by ring
      _ = 2 ^ n * (2 * d σ) := by rw [← this]
      _ = 2 ^ (n + 1) * d σ := by ring

theorem thm (δ : ℚ) (k : ℕ) (d : List Bool → ℝ) (σ : List Bool)
    (hδ : 1 < δ) (hk : 0 < k) (hm : IsMartingale d) (hd : 0 < d σ) :
    k ≤ (Finset.univ.filter fun τ : Fin (len δ k) → Bool =>
      d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ).card := by
  set L := len δ k with hL
  set good := (Finset.univ.filter fun τ : Fin L → Bool => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
  set bad := (Finset.univ.filter fun τ : Fin L → Bool => ¬ d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
  have hcard : good.card + bad.card = 2 ^ L := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L → Bool)))
      (fun τ : Fin L → Bool => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
    rw [this]
    simp
  have hδR : (1 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hbad : (bad.card : ℝ) * ((δ : ℝ) * d σ) ≤ 2 ^ L * d σ := by
    rw [← sum_eq d hm L σ]
    calc (bad.card : ℝ) * ((δ : ℝ) * d σ) = ∑ τ ∈ bad, (δ : ℝ) * d σ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ bad, d (σ ++ List.ofFn τ) := by
          apply Finset.sum_le_sum
          intro τ hτ
          exact not_lt.mp (Finset.mem_filter.mp hτ).2
      _ ≤ ∑ τ : Fin L → Bool, d (σ ++ List.ofFn τ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun τ _ _ => hm.1 _)
  have hbad' : (bad.card : ℝ) * (δ : ℝ) ≤ 2 ^ L := by
    by_contra hcon
    push_neg at hcon
    have := mul_lt_mul_of_pos_right hcon hd
    nlinarith
  have hceil : ((k : ℚ) + 1) / (1 - 1 / δ) ≤ (L : ℚ) := Nat.le_ceil _
  have hpos : (0 : ℚ) < 1 - 1 / δ := by
    have : 1 / δ < 1 := by
      rw [div_lt_one (by linarith)]
      exact hδ
    linarith
  have h1 : ((k : ℚ) + 1) ≤ (L : ℚ) * (1 - 1 / δ) := (div_le_iff₀ hpos).mp hceil
  have h2 : ((k : ℚ) + 1) * δ ≤ (L : ℚ) * (δ - 1) := by
    have h := mul_le_mul_of_nonneg_right h1 (show (0 : ℚ) ≤ δ by linarith)
    have e : (L : ℚ) * (1 - 1 / δ) * δ = (L : ℚ) * (δ - 1) := by
      have : δ ≠ 0 := by linarith
      field_simp
    rwa [e] at h
  have h3 : ((k : ℝ) + 1) * (δ : ℝ) ≤ (L : ℝ) * ((δ : ℝ) - 1) := by exact_mod_cast h2
  have h4 : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hcardR : (good.card : ℝ) + (bad.card : ℝ) = 2 ^ L := by exact_mod_cast hcard
  have hfin : (k : ℝ) < (good.card : ℝ) := by
    by_contra hcon
    push_neg at hcon
    have e1 : (good.card : ℝ) * (δ : ℝ) ≤ (k : ℝ) * (δ : ℝ) :=
      mul_le_mul_of_nonneg_right hcon (by linarith)
    have e2 : (L : ℝ) * ((δ : ℝ) - 1) ≤ 2 ^ L * ((δ : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right h4 (by linarith)
    have e3 : (good.card : ℝ) * (δ : ℝ) + (bad.card : ℝ) * (δ : ℝ) = 2 ^ L * (δ : ℝ) := by
      rw [← hcardR]; ring
    nlinarith
  exact_mod_cast hfin.le

end Fab4T

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := by
  intro δ k d σ hδ hk hm hd
  exact Fab4T.thm δ k d σ hδ hk hm hd
