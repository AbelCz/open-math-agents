import OMAStatements.S_mo_444831

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_444831 Filter Topology

lemma eval_approx {ι : Type} (s : Finset ι) (a r : ι → ℝ) (N : ℕ) (x : ℂ) :
    (approx s a r N).eval x = ∑ i ∈ s.filter (fun i => r i ≠ 0),
      (a i : ℂ) * ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * x) ^ k / k.factorial := by
  unfold approx
  rw [Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_monomial, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold term
  rw [mul_one, mul_pow, mul_comm]
  ring

theorem tail_exp (M : ℝ) (δ : ℝ) (hδ : 0 < δ) : ∃ N0 : ℕ, ∀ N ≥ N0, ∀ z : ℂ, ‖z‖ ≤ M →
    ‖Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / (k.factorial : ℂ)‖ ≤ δ := by
  have hs : Summable (fun n : ℕ => |M| ^ n / (n.factorial : ℝ)) := Real.summable_pow_div_factorial |M|
  have ht := tendsto_sum_nat_add (fun n : ℕ => |M| ^ n / (n.factorial : ℝ))
  obtain ⟨N0, hN0⟩ := (ht.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨N0, fun N hN z hz => ?_⟩
  have hzM : ‖z‖ ≤ |M| := hz.trans (le_abs_self M)
  have hbd : ∀ n : ℕ, ‖z ^ n / (n.factorial : ℂ)‖ ≤ |M| ^ n / (n.factorial : ℝ) := by
    intro n
    rw [norm_div, norm_pow]
    have : ‖(n.factorial : ℂ)‖ = (n.factorial : ℝ) := by simp
    rw [this]
    gcongr
  have hsz : Summable (fun n : ℕ => z ^ n / (n.factorial : ℂ)) :=
    Summable.of_norm_bounded hs hbd
  have hsum : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z
    rwa [← Complex.exp_eq_exp_ℂ] at this
  have h1 := hsz.sum_add_tsum_nat_add N
  have h2 : Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / (k.factorial : ℂ) =
      ∑' k, z ^ (k + N) / ((k + N).factorial : ℂ) := by
    rw [hsum.tsum_eq] at h1
    rw [← h1]; ring
  rw [h2]
  have hs2 : Summable (fun k : ℕ => |M| ^ (k + N) / ((k + N).factorial : ℝ)) :=
    (summable_nat_add_iff N).2 hs
  calc ‖∑' k, z ^ (k + N) / ((k + N).factorial : ℂ)‖
      ≤ ∑' k, ‖z ^ (k + N) / ((k + N).factorial : ℂ)‖ := norm_tsum_le_tsum_norm
        (hsz.comp_injective (add_left_injective N)).norm
    _ ≤ ∑' k : ℕ, |M| ^ (k + N) / ((k + N).factorial : ℝ) :=
        Summable.tsum_le_tsum (fun k => hbd _) (hsz.comp_injective (add_left_injective N)).norm hs2
    _ ≤ δ := (hN0 N hN).le

theorem OMA.solution : type_of% @OMA.S_mo_444831.main := by
  classical
  intro ι s a r R ε hR hε
  set c : ℝ := (s.card : ℝ) + 1 with hc
  have hc0 : 0 < c := by positivity
  have hδ : ∀ i : ι, 0 < ε / (c * (|a i| + 1)) := fun i => by positivity
  have hN : ∀ i : ι, ∃ N0 : ℕ, ∀ N ≥ N0, ∀ z : ℂ, ‖z‖ ≤ ‖Complex.log (r i : ℂ)‖ * R →
      ‖Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / (k.factorial : ℂ)‖ ≤ ε / (c * (|a i| + 1)) :=
    fun i => tail_exp _ _ (hδ i)
  choose Nf hNf using hN
  refine ⟨s.sup Nf, fun x hx => ?_⟩
  set s' := s.filter (fun i => r i ≠ 0) with hs'
  have hsplit : (∑ i ∈ s, a i * r i ^ x) = (∑ i ∈ s', a i * r i ^ x) +
      (if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => r i ≠ 0)]
    congr 1
    have : s.filter (fun i => ¬ r i ≠ 0) = s.filter (fun i => r i = 0) := by
      simp
    rw [this]
    by_cases h0 : x = 0
    · subst h0; simp
    · rw [if_neg h0]
      refine Finset.sum_eq_zero fun i hi => ?_
      have : r i = 0 := (Finset.mem_filter.1 hi).2
      rw [this, Real.zero_rpow h0, mul_zero]
  rw [eval_approx, hsplit]
  have hre : (∑ i ∈ s', (a i : ℂ) * ∑ k ∈ Finset.range (s.sup Nf),
      (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ)).re =
      ∑ i ∈ s', a i * (∑ k ∈ Finset.range (s.sup Nf),
      (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.re_ofReal_mul _ _
  rw [hre]
  have key : ∀ i ∈ s', |a i * r i ^ x - a i * (∑ k ∈ Finset.range (s.sup Nf),
      (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ)).re| ≤ ε / c := by
    intro i hi
    have hi' : i ∈ s := (Finset.mem_filter.1 hi).1
    have hri : r i ≠ 0 := (Finset.mem_filter.1 hi).2
    have hpow : r i ^ x = (Complex.exp (Complex.log (r i : ℂ) * (x : ℂ))).re := by
      rw [Real.rpow_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast hri)]
    have hb := hNf i (s.sup Nf) (Finset.le_sup hi') (Complex.log (r i : ℂ) * (x : ℂ)) (by
      rw [norm_mul]
      gcongr
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hx)
    rw [hpow, ← mul_sub, ← Complex.sub_re, abs_mul]
    calc |a i| * |(Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) - ∑ k ∈ Finset.range (s.sup Nf),
          (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ)).re|
        ≤ |a i| * (ε / (c * (|a i| + 1))) := by
          gcongr
          exact (Complex.abs_re_le_norm _).trans hb
      _ ≤ ε / c := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hc0]
          have : 0 ≤ ε * c := by positivity
          nlinarith [abs_nonneg (a i), mul_nonneg this (abs_nonneg (a i))]
  have hsub : |(∑ i ∈ s', a i * r i ^ x) + (if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0) -
      ((∑ i ∈ s', a i * (∑ k ∈ Finset.range (s.sup Nf),
        (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ)).re) +
        if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0)| < ε := by
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ s', (a i * r i ^ x - a i * (∑ k ∈ Finset.range (s.sup Nf),
          (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ)).re)|
        ≤ ∑ i ∈ s', |a i * r i ^ x - a i * (∑ k ∈ Finset.range (s.sup Nf),
          (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ)).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s', ε / c := Finset.sum_le_sum key
      _ = s'.card * (ε / c) := by simp
      _ ≤ s.card * (ε / c) := by
          gcongr
          exact Finset.filter_subset _ _
      _ < ε := by
          rw [hc, mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  exact hsub
