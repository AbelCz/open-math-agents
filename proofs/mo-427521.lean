import OMAStatements.S_mo_427521

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_427521.main := by
  intro f hf N A
  set μ : ℕ → ℝ := fun i => ∫ x in Icc (0 : ℝ) 1, f x * x ^ i with hμ
  have hint : ∀ i : ℕ, IntegrableOn (fun x => f x * x ^ i) (Icc (0:ℝ) 1) := by
    intro i
    have := IntegrableOn.continuousOn_mul (g := fun x : ℝ => x ^ i)
      (continuous_pow i).continuousOn hf isCompact_Icc
    simpa [mul_comm] using this
  let T : Matrix (Fin N) (Fin N) ℝ := fun m n =>
    if (m : ℕ) ≤ n then (Nat.choose n m : ℝ) * μ (n - m) else 0
  let V : Matrix (Fin N) (Fin N) ℝ := Matrix.vandermonde (fun k : Fin N => (k : ℝ))
  have hAVT : A = V * T := by
    ext k n
    rw [Matrix.mul_apply]
    simp only [A, V, T, Matrix.vandermonde_apply]
    have h1 : ∀ x : ℝ, f x * (x + (k.val : ℝ)) ^ n.val =
        ∑ m ∈ Finset.range (n.val + 1), (k.val : ℝ) ^ m * (Nat.choose n.val m : ℝ) *
          (f x * x ^ (n.val - m)) := by
      intro x
      rw [add_comm, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    simp_rw [h1]
    rw [integral_finset_sum _ (fun m _ => (hint _).const_mul _)]
    simp_rw [integral_const_mul]
    have hn : n.val < N := n.2
    rw [Fin.sum_univ_eq_sum_range (fun m => (k.val : ℝ) ^ m *
      (if m ≤ n.val then (Nat.choose n.val m : ℝ) * μ (n.val - m) else 0)) N]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (· ≤ n.val)]
    have hf1 : (Finset.range N).filter (· ≤ n.val) = Finset.range (n.val + 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf1, Finset.sum_eq_zero (s := (Finset.range N).filter (¬ · ≤ n.val)) (by
      intro m hm
      simp only [Finset.mem_filter] at hm
      simp [hm.2]), add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_range] at hm
    simp [show m ≤ n.val by omega]
    ring
  have hT : T.det = (μ 0) ^ N := by
    have hup : T.BlockTriangular id := by
      intro i j hij
      simp only [T, id] at *
      rw [if_neg (by exact not_le.mpr hij)]
    rw [Matrix.det_of_upperTriangular hup]
    simp [T]
  show A.det = _
  have h0 : μ 0 = ∫ x in Icc (0 : ℝ) 1, f x := by simp [hμ]
  rw [hAVT, Matrix.det_mul, hT, Matrix.det_vandermonde, h0]
  ring
