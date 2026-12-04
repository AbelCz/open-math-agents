import OMAStatements.S_arxiv_2104_11713

open OMA.S_arxiv_2104_11713 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11713.main := by
  intro n a ha b₀ b
  have key : ∀ m : Fin (n + 1) → ℤ, (∀ i, b₀ = b i + m i * a i) →
      CharacterWeight a b₀ b (b₀ - ∑ i, m i) := by
    intro m hm t₀ t ht
    have h1 : ∀ i, t i ^ b i = t i ^ b₀ * ((t₀ * ∏ j, t j) ^ (m i))⁻¹ := by
      intro i
      rw [← ht i, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add]
      congr 1
      linarith [hm i, mul_comm (m i) (a i : ℤ)]
    have h2 : ∀ (χ : ℂˣ) (s : Finset (Fin (n + 1))), ∏ i ∈ s, χ ^ m i = χ ^ ∑ i ∈ s, m i := by
      intro χ s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_zpow, h2,
      zpow_sub, mul_zpow]
    simp [mul_zpow, mul_assoc, div_eq_mul_inv]
  refine ⟨⟨?_, ?_⟩, key⟩
  · rintro ⟨u, hu⟩ i
    have hai : a i ≠ 0 := by have := ha i; omega
    have hp := Complex.isPrimitiveRoot_exp (a i) hai
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (a i)) with hz
    let ζ : ℂˣ := Units.mk0 z (Complex.exp_ne_zero _)
    have hζ : ζ ^ (a i) = 1 := by
      ext; simp [ζ, hp.pow_eq_one]
    have hprod : ∏ j, (Function.update (1 : Fin (n + 1) → ℂˣ) i ζ) j = ζ := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ i)]; simp
    have h := hu ζ⁻¹ (Function.update 1 i ζ) (by
      intro j
      rw [hprod]
      by_cases hj : j = i
      · subst hj; simp [hζ]
      · simp [Function.update_of_ne hj])
    rw [hprod] at h
    have hprod2 : ∏ j, (Function.update (1 : Fin (n + 1) → ℂˣ) i ζ) j ^ b j = ζ ^ b i := by
      rw [Fintype.prod_eq_single i]
      · simp
      · intro j hj; simp [Function.update_of_ne hj]
    rw [hprod2] at h
    simp only [inv_mul_cancel, one_zpow, inv_zpow, ← zpow_neg, ← zpow_add] at h
    have h2 : z ^ (-b₀ + b i) = 1 := by
      have := congrArg (fun x : ℂˣ => (x : ℂ)) h
      simpa [ζ] using this
    have := (hp.zpow_eq_one_iff_dvd _).1 h2
    have h3 : (a i : ℤ) ∣ -(-b₀ + b i) := (dvd_neg).2 this
    convert h3 using 1; ring
  · intro h
    choose m hm using h
    exact ⟨_, key m (fun i => by linarith [hm i, mul_comm (m i) (a i : ℤ)])⟩
