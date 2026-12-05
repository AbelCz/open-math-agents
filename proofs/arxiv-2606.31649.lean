import OMAStatements.S_arxiv_2606_31649

-- Problem: Tamagawa ratios and unbounded Selmer moments
-- Upstream: formal-conjectures statements/arxiv-2606.31649.lean:0 (declaration OMA.S_arxiv_2606_31649.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset in
theorem son16_harm (N : ℕ) : ∑ k ∈ Icc 1 N, 1 / Real.sqrt k ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have h2 : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have hs : Real.sqrt N ^ 2 = N := Real.sq_sqrt h1
    have hs2 : Real.sqrt ((N+1:ℕ):ℝ) ^ 2 = (N:ℝ)+1 := by push_cast; exact Real.sq_sqrt h2.le
    set a := Real.sqrt N
    set b := Real.sqrt ((N+1:ℕ):ℝ)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 < b := Real.sqrt_pos.mpr (by push_cast; exact h2)
    have hab : a < b := by nlinarith
    have : 1 / b ≤ 2 * b - 2 * a := by
      rw [div_le_iff₀ hb]; nlinarith
    linarith

theorem son16_sqrtprod (t : Finset ℕ) :
    Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ) = ∏ p ∈ t, Real.sqrt p := by
  push_cast
  exact Real.sqrt_prod t (fun _ _ => Nat.cast_nonneg _)

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_31649.main := by
  intro F hF hnn hsq c₀ hc hFp0 x z hx hz
  classical
  set y := Real.log x with hy
  have hy0 : 0 ≤ y := Real.log_nonneg (by linarith)
  set P : Finset ℕ := (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime with hP
  have hz0 : 0 < z := by linarith
  set S := OMA.S_arxiv_2606_31649.smoothRange x z with hS
  have step1 : ∑ n ∈ S, F n ≤ ∑ n ∈ S, F n * Real.sqrt n / Real.sqrt z := by
    apply Finset.sum_le_sum
    intro n hn
    have hn' : z ≤ (n:ℝ) := by
      simp only [hS, OMA.S_arxiv_2606_31649.smoothRange, Finset.mem_filter] at hn; exact hn.2.1
    have : Real.sqrt z ≤ Real.sqrt n := Real.sqrt_le_sqrt hn'
    have hzp : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
    rw [le_div_iff₀ hzp]
    exact mul_le_mul_of_nonneg_left this (hnn n)
  rw [← Finset.sum_div] at step1
  have hpS : ∀ n ∈ S, ∀ p ∈ n.primeFactors, p ∈ P := by
    intro n hn p hp
    have hn2 := hn
    simp only [hS, OMA.S_arxiv_2606_31649.smoothRange, Finset.mem_filter] at hn2
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdv := Nat.dvd_of_mem_primeFactors hp
    have hle := hn2.2.2.2 p hpp hdv
    simp only [hP, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpp⟩
    have : (p:ℝ) < (⌊y⌋₊ : ℝ) + 1 := by
      have := Nat.lt_floor_add_one y
      linarith
    have : p < ⌊y⌋₊ + 1 := by exact_mod_cast this
    exact this
  have step2 : ∑ n ∈ S, F n * Real.sqrt n ≤ ∏ p ∈ P, (1 + F p * Real.sqrt p) := by
    rw [Finset.prod_one_add]
    have e1 : ∑ n ∈ S, F n * Real.sqrt n = ∑ n ∈ S.filter Squarefree, F n * Real.sqrt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : Squarefree n
      · simp [h]
      · simp [h, hsq n h]
    rw [e1]
    have hinj : Set.InjOn (fun n => n.primeFactors) (S.filter Squarefree : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      have := Nat.prod_primeFactors_of_squarefree ha.2
      have h2 := Nat.prod_primeFactors_of_squarefree hb.2
      simp only at hab
      rw [← this, ← h2, hab]
    have e2 : ∑ n ∈ S.filter Squarefree, F n * Real.sqrt n
        = ∑ t ∈ (S.filter Squarefree).image (fun n => n.primeFactors),
            F (∏ p ∈ t, p) * Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Nat.prod_primeFactors_of_squarefree hn.2]
    rw [e2]
    have e3 : ∀ t ∈ P.powerset, F (∏ p ∈ t, p) * Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ)
        = ∏ p ∈ t, (F p * Real.sqrt p) := by
      intro t ht
      have htp : ∀ p ∈ t, p.Prime := fun p hp => by
        have := Finset.mem_powerset.mp ht hp
        simp only [hP, Finset.mem_filter] at this; exact this.2
      rw [hF.map_prod_of_prime t htp, Finset.prod_mul_distrib, son16_sqrtprod]
    have hsub : (S.filter Squarefree).image (fun n => n.primeFactors) ⊆ P.powerset := by
      intro t ht
      rw [Finset.mem_image] at ht
      obtain ⟨n, hn, rfl⟩ := ht
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_powerset]
      intro p hp
      exact hpS n hn.1 p hp
    calc _ ≤ ∑ t ∈ P.powerset, F (∏ p ∈ t, p) * Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro t _ _
          exact mul_nonneg (hnn _) (Real.sqrt_nonneg _)
      _ = _ := Finset.sum_congr rfl e3
  have step3 : ∏ p ∈ P, (1 + F p * Real.sqrt p) ≤ Real.exp (2 * c₀ * Real.sqrt y) := by
    have h1 : ∏ p ∈ P, (1 + F p * Real.sqrt p) ≤ ∏ p ∈ P, Real.exp (c₀ * (1 / Real.sqrt p)) := by
      apply Finset.prod_le_prod
      · intro p _; have := hnn p; have := Real.sqrt_nonneg (p:ℝ); positivity
      · intro p hp
        have hpp : p.Prime := by simp only [hP, Finset.mem_filter] at hp; exact hp.2
        have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
        have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
        have hsq' : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
        have hle : F p * Real.sqrt p ≤ c₀ * (1 / Real.sqrt p) := by
          have h3 : F p ≤ c₀ / p := hFp0 p hpp
          calc F p * Real.sqrt p ≤ c₀ / p * Real.sqrt p :=
                mul_le_mul_of_nonneg_right h3 hs0.le
            _ = c₀ * (1 / Real.sqrt p) := by
                have hpne : (p:ℝ) ≠ 0 := hp0.ne'
                have : Real.sqrt p ≠ 0 := hs0.ne'
                field_simp
                nlinarith [hsq']
        calc 1 + F p * Real.sqrt p ≤ Real.exp (F p * Real.sqrt p) := by
              have := Real.add_one_le_exp (F p * Real.sqrt p); linarith
          _ ≤ _ := Real.exp_le_exp.mpr hle
    refine h1.trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    have hsum : ∑ p ∈ P, 1 / Real.sqrt p ≤ 2 * Real.sqrt y := by
      calc ∑ p ∈ P, 1 / Real.sqrt p ≤ ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, 1 / Real.sqrt k := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [hP, Finset.mem_filter, Finset.mem_range] at hp
              rw [Finset.mem_Icc]
              exact ⟨hp.2.one_lt.le, by omega⟩
            · intro k _ _; positivity
        _ ≤ 2 * Real.sqrt (⌊y⌋₊ : ℝ) := son16_harm _
        _ ≤ 2 * Real.sqrt y := by
            gcongr
            exact Nat.floor_le hy0
    nlinarith
  have hzp : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  calc _ ≤ _ := step1
    _ ≤ Real.exp (2 * c₀ * Real.sqrt y) / Real.sqrt z := by
        gcongr
        exact step2.trans step3
