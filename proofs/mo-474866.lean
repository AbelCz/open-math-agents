import OMAStatements.S_mo_474866
import Mathlib

open Matrix OMA.S_mo_474866
open scoped Matrix.Norms.Operator

private def scC {n : ℕ} (c : ℝ) (a : Coeff n) : Coeff n :=
  ⟨c • a.val, fun i j => by simp [a.2 i j]⟩

private def zC {n : ℕ} : Coeff n := ⟨0, fun i j => by simp⟩

private lemma lower_sc {n : ℕ} (c : ℝ) (a : Coeff n) : lower (scC c a) = c • lower a := by
  simp only [lower, scC]
  ext i j <;> rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

private lemma upper_sc {n : ℕ} (c : ℝ) (a : Coeff n) : upper (scC c a) = c • upper a := by
  simp only [upper, scC]
  ext i j <;> rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

private lemma lower_z {n : ℕ} : lower (zC : Coeff n) = 0 := by
  simp only [lower, zC]
  ext i j <;> rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

private lemma upper_z {n : ℕ} : upper (zC : Coeff n) = 0 := by
  simp only [upper, zC]
  ext i j <;> rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

private lemma word_append {n : ℕ} (h : ℝ) (L1 L2 : List (Pair n)) :
    word h (L1 ++ L2) = word h L1 * word h L2 := by
  simp [word, List.map_append, List.prod_append]

private lemma word_cons {n : ℕ} (h : ℝ) (p : Pair n) (L : List (Pair n)) :
    word h (p :: L) = (NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2)) * word h L := by
  simp [word]

private lemma word_replicate {n : ℕ} (h : ℝ) (m : ℕ) (q : Pair n) :
    word h (List.replicate m q) =
      (NormedSpace.exp (h • lower q.1) * NormedSpace.exp (h • upper q.2)) ^ m := by
  simp [word, List.map_replicate, List.prod_replicate]

private noncomputable def pieces {n : ℕ} (m : ℕ) (p : Pair n) : List (Pair n) :=
  List.replicate m (scC (1 / (m : ℝ)) p.1, zC) ++ List.replicate m (zC, scC (1 / (m : ℝ)) p.2)

private lemma word_pieces {n : ℕ} (h : ℝ) (m : ℕ) (hm : 0 < m) (p : Pair n) :
    word h (pieces m p) = NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold pieces
  rw [word_append, word_replicate, word_replicate]
  simp only [lower_sc, upper_sc, lower_z, upper_z, smul_zero, NormedSpace.exp_zero, mul_one, one_mul]
  congr 1
  · rw [← Matrix.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [← Matrix.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    field_simp

private lemma word_flat {n : ℕ} (h : ℝ) (m : ℕ) (hm : 0 < m) (L : List (Pair n)) :
    word h (L.flatMap (pieces m)) = word h L := by
  induction L with
  | nil => simp [word]
  | cons p L ih =>
    rw [List.flatMap_cons, word_append, word_pieces h m hm, ih, word_cons]

theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n _ A B C h hC hM L hf ε hε
  have hnn : ∀ p : Pair n, 0 ≤ ‖lower p.1‖ + ‖upper p.2‖ := fun p =>
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (L.map fun p => ‖lower p.1‖ + ‖upper p.2‖).sum := ⟨_, rfl⟩
  have hnnl : ∀ x ∈ L.map (fun p : Pair n => ‖lower p.1‖ + ‖upper p.2‖), 0 ≤ x := by
    intro x hx
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hx
    rw [← hq]; exact hnn q
  have hσ0 : 0 ≤ σ := hσ ▸ List.sum_nonneg hnnl
  obtain ⟨m, hm⟩ := exists_nat_gt (σ / ε)
  have hmpos : 0 < m := by
    have : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg hσ0 hε.le) hm
    exact_mod_cast this
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hσm : σ < m * ε := by
    rw [div_lt_iff₀ hε] at hm; exact hm
  have hle : ∀ p ∈ L, ‖lower p.1‖ + ‖upper p.2‖ ≤ σ := by
    intro p hp
    rw [hσ]
    exact List.single_le_sum hnnl _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  refine ⟨L.flatMap (pieces m), ?_, ?_⟩
  · rw [word_flat h m hmpos L]; exact hf
  · intro q hq
    obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
    have hl := hle p hp
    have h1 : ‖lower p.1‖ ≤ σ := by linarith [norm_nonneg (upper p.2)]
    have h2 : ‖upper p.2‖ ≤ σ := by linarith [norm_nonneg (lower p.1)]
    unfold pieces at hq'
    rcases List.mem_append.mp hq' with hq1 | hq1
    · have := List.eq_of_mem_replicate hq1
      subst this
      refine ⟨?_, ?_⟩
      · simp only [lower_sc, norm_smul, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]
        rw [one_div, inv_mul_lt_iff₀ hmR]
        linarith
      · simp [upper_z, hε]
    · have := List.eq_of_mem_replicate hq1
      subst this
      refine ⟨?_, ?_⟩
      · simp [lower_z, hε]
      · simp only [upper_sc, norm_smul, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]
        rw [one_div, inv_mul_lt_iff₀ hmR]
        linarith
