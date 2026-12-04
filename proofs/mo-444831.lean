import OMAStatements.S_mo_444831

open OMA.S_mo_444831 Filter Topology

lemma eval_approx {ι : Type} (s : Finset ι) (a r : ι → ℝ) (N : ℕ) (x : ℂ) :
    (approx s a r N).eval x = ∑ i ∈ s.filter (fun i => r i ≠ 0),
      (a i : ℂ) * ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * x) ^ k / k.factorial := by
  unfold approx term
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_one, mul_pow]
  ring

lemma term_bound (a r : ℝ) (hr : r ≠ 0) (x M : ℝ) (N : ℕ)
    (hM : ‖Complex.log (r : ℂ) * (x : ℂ)‖ ≤ M) (hN : M / (N + 1 : ℝ) ≤ 1 / 2) :
    |a * r ^ x - ((a : ℂ) * ∑ k ∈ Finset.range N,
      (Complex.log (r : ℂ) * (x : ℂ)) ^ k / k.factorial).re| ≤ |a| * (M ^ N / N.factorial * 2) := by
  set z := Complex.log (r : ℂ) * (x : ℂ) with hz
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h1 : r ^ x = (Complex.exp z).re := by
    rw [Real.rpow_def, Complex.cpow_def_of_ne_zero hrc]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hN' : ‖z‖ / (N.succ : ℝ) ≤ 1 / 2 := by
    refine le_trans ?_ hN
    rw [Nat.cast_succ]
    gcongr
  have h2 := Complex.exp_bound' hN'
  have h3 : ‖z‖ ^ N / (N.factorial : ℝ) * 2 ≤ M ^ N / (N.factorial : ℝ) * 2 := by
    gcongr
  have h4 : a * r ^ x - ((a : ℂ) * ∑ k ∈ Finset.range N, z ^ k / k.factorial).re
      = a * (Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / k.factorial).re := by
    rw [h1, Complex.re_ofReal_mul, Complex.sub_re]; ring
  rw [h4, abs_mul]
  gcongr
  exact (Complex.abs_re_le_norm _).trans (h2.trans h3)

theorem OMA.solution : type_of% @OMA.S_mo_444831.main := by
  intro ι s a r R ε hR hε
  classical
  set L : ℝ := ∑ i ∈ s, ‖Complex.log (r i : ℂ)‖ with hL
  set M : ℝ := L * R with hMdef
  set A : ℝ := ∑ i ∈ s.filter (fun i => r i ≠ 0), |a i| with hA
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM0 : 0 ≤ M := mul_nonneg hL0 hR
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : Tendsto (fun n : ℕ => (A * 2 + 1) * (M ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop M).const_mul (A * 2 + 1)
  have h2 : ∀ᶠ n : ℕ in atTop, 2 * M ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * M)
  obtain ⟨N, hN1, hN2⟩ := ((h1.eventually_lt_const hε).and h2).exists
  have hNM : M / (N + 1 : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨N, fun x hx => ?_⟩
  have hsplit : ∑ i ∈ s, a i * r i ^ x =
      ∑ i ∈ s.filter (fun i => r i ≠ 0), a i * r i ^ x +
      (if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => r i ≠ 0)]
    congr 1
    have : s.filter (fun i => ¬ r i ≠ 0) = s.filter (fun i => r i = 0) := by
      ext i; simp
    rw [this]
    split_ifs with hx0
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [hx0]
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2, Real.zero_rpow hx0, mul_zero]
  have hev := eval_approx s a r N (x : ℂ)
  have hgoal : (∑ i ∈ s, a i * r i ^ x) -
        (((approx s a r N).eval (x : ℂ)).re +
          if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0) =
      ∑ i ∈ s.filter (fun i => r i ≠ 0), (a i * r i ^ x - ((a i : ℂ) * ∑ k ∈ Finset.range N,
        (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / k.factorial).re) := by
    rw [hsplit, hev, Complex.re_sum, Finset.sum_sub_distrib]
    ring
  have key : |∑ i ∈ s.filter (fun i => r i ≠ 0), (a i * r i ^ x - ((a i : ℂ) * ∑ k ∈ Finset.range N,
        (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / k.factorial).re)| < ε := by
    calc _ ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0), |a i * r i ^ x - ((a i : ℂ) * ∑ k ∈ Finset.range N,
        (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / k.factorial).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0), |a i| * (M ^ N / N.factorial * 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_filter.mp hi
        refine term_bound (a i) (r i) hi'.2 x M N ?_ hNM
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have : ‖Complex.log (r i : ℂ)‖ ≤ L :=
          Finset.single_le_sum (f := fun i => ‖Complex.log (r i : ℂ)‖)
            (fun _ _ => norm_nonneg _) hi'.1
        exact mul_le_mul this hx (abs_nonneg _) hL0
      _ = A * 2 * (M ^ N / N.factorial) := by rw [← Finset.sum_mul]; ring
      _ ≤ (A * 2 + 1) * (M ^ N / N.factorial) := by
        gcongr; linarith
      _ < ε := hN1
  convert key using 2
