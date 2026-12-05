import OMAStatements.S_mo_414524
import Mathlib

open Filter Topology
open OMA.S_mo_414524

private lemma hlow (M : ℕ) (hM : 0 < M) :
    (2 * M : ℝ) ≤ ‖S 2 (fun _ => 0) 1 (2 * M)‖ := by
  classical
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  let B : Finset (Fin 2 → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(2 * M : ℤ)) (2 * M))
  let g : (Fin 2 → ℤ) → ℝ := fun m => (Real.sqrt (∑ i, (m i : ℝ) ^ 2))⁻¹
  let F : Finset (Fin 2 → ℤ) := B.filter (fun m => m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ (2 * M : ℝ))
  have hTeq : {m : Fin 2 → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ (2 * M : ℝ)} = (F : Set (Fin 2 → ℤ)) := by
    ext m
    simp only [Set.mem_setOf_eq, Finset.coe_filter, F, B, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨fun i => ?_, h0, h1⟩
      have h1' : ∑ j, (m j : ℝ) ^ 2 ≤ (2 * M : ℝ) ^ 2 :=
        (Real.sqrt_le_left (by positivity : (0:ℝ) ≤ 2 * M)).mp h1
      have h2 : (m i : ℝ) ^ 2 ≤ ∑ j, (m j : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun j => (m j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h3 : |(m i : ℝ)| ≤ 2 * M := abs_le_of_sq_le_sq' (by linarith) (by positivity) |> fun h => abs_le.mpr h
      have h4 := abs_le.mp h3
      constructor
      · have : (-(2 * M : ℤ) : ℝ) ≤ m i := by push_cast; linarith [h4.1]
        exact_mod_cast this
      · have : (m i : ℝ) ≤ ((2 * M : ℤ) : ℝ) := by push_cast; linarith [h4.2]
        exact_mod_cast this
    · rintro ⟨_, h0, h1⟩
      exact ⟨h0, h1⟩
  have hS : S 2 (fun _ => 0) 1 (2 * M) = ((∑ m ∈ F, g m : ℝ) : ℂ) := by
    unfold S
    rw [hTeq, finsum_mem_coe_finset]
    push_cast
    apply Finset.sum_congr rfl
    intro m _
    simp [g]
  rw [hS, Complex.norm_real, Real.norm_eq_abs]
  have hnn : 0 ≤ ∑ m ∈ F, g m := Finset.sum_nonneg (fun m _ => by simp only [g]; positivity)
  rw [abs_of_nonneg hnn]
  -- lower bound by the smaller box
  let B1 : Finset (Fin 2 → ℤ) := (Fintype.piFinset (fun _ => Finset.Icc (-(M : ℤ)) M)).filter (· ≠ 0)
  have hsub : B1 ⊆ F := by
    intro m hm
    simp only [B1, F, B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hm ⊢
    obtain ⟨hb, h0⟩ := hm
    refine ⟨fun i => ?_, h0, ?_⟩
    · have := hb i; constructor <;> omega
    · rw [Real.sqrt_le_left (by positivity)]
      have : ∀ i, (m i : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        intro i
        have h1 := hb i
        have h2 : (m i : ℝ) ≤ M := by exact_mod_cast h1.2
        have h3 : (-(M : ℝ)) ≤ m i := by exact_mod_cast (by omega : -(M:ℤ) ≤ m i)
        nlinarith
      have h4 := this 0
      have h5 := this 1
      simp [Fin.sum_univ_two]
      nlinarith
  have hterm : ∀ m ∈ B1, 1 / (2 * (M : ℝ)) ≤ g m := by
    intro m hm
    simp only [B1, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hm
    obtain ⟨hb, h0⟩ := hm
    have hpos : 0 < Real.sqrt (∑ i, (m i : ℝ) ^ 2) := by
      apply Real.sqrt_pos.mpr
      by_contra hc
      apply h0
      funext i
      have : ∀ j, (m j : ℝ) ^ 2 = 0 := by
        intro j
        have h1 : (m j : ℝ) ^ 2 ≤ ∑ j, (m j : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun j => (m j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
        have h2 : 0 ≤ (m j : ℝ) ^ 2 := sq_nonneg _
        linarith [not_lt.mp hc]
      have := this i
      simpa using this
    have hle : Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ 2 * M := by
      rw [Real.sqrt_le_left (by positivity)]
      have : ∀ i, (m i : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        intro i
        have h1 := hb i
        have h2 : (m i : ℝ) ≤ M := by exact_mod_cast h1.2
        have h3 : (-(M : ℝ)) ≤ m i := by exact_mod_cast h1.1
        nlinarith
      have h4 := this 0
      have h5 := this 1
      simp [Fin.sum_univ_two]
      nlinarith
    simp only [g]
    rw [one_div]
    exact inv_anti₀ hpos hle
  have hcard : (B1.card : ℝ) = (2 * M + 1) ^ 2 - 1 := by
    have : B1.card = (2 * M + 1) ^ 2 - 1 := by
      simp only [B1]
      rw [Finset.filter_ne' , Finset.card_erase_of_mem]
      · rw [Fintype.card_piFinset]; simp [Int.card_Icc]
        have h2 : ((M : ℤ) + 1 + M).toNat = 2 * M + 1 := by omega
        rw [h2]
      · simp [Fintype.mem_piFinset]
    have h1 : 1 ≤ (2 * M + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [this]; push_cast [Nat.cast_sub h1]; ring
  calc (2 * M : ℝ) ≤ ∑ m ∈ B1, 1 / (2 * (M : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith
    _ ≤ ∑ m ∈ B1, g m := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ F, g m := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by simp only [g]; positivity)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := by
  intro h
  obtain ⟨L, hL⟩ := (h 2 le_rfl (fun _ => 0) 1 one_pos).1 (by norm_num)
  have hev : ∀ᶠ R : ℝ in atTop, ‖S 2 (fun _ => 0) 1 R‖ < ‖L‖ + 1 :=
    hL.norm.eventually_lt_const (by linarith)
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp hev
  obtain ⟨M, hM⟩ := exists_nat_gt (max R0 (‖L‖ + 1))
  have hMpos : 0 < M := by
    have : (0:ℝ) < M := lt_of_le_of_lt (le_trans (norm_nonneg L |> fun h => by linarith) (le_max_right _ _)) hM
    exact_mod_cast this
  have h1 := hlow M hMpos
  have h2 := hR0 (2 * M) (by have := le_max_left R0 (‖L‖+1); nlinarith)
  have := le_max_right R0 (‖L‖ + 1)
  linarith
