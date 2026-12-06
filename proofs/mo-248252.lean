import OMAStatements.S_mo_248252
theorem OMA.solution : type_of% @OMA.S_mo_248252.main := by
  classical
  intro S hS
  set p : Polynomial ℝ := Polynomial.X + ∏ s ∈ S, (Polynomial.X - Polynomial.C s) with hp
  have hpos : ∀ s ∈ S, 0 < s := fun s hs => (hS hs).1
  have hev : ∀ x : ℝ, p.eval x = x + ∏ s ∈ S, (x - s) := by
    intro x; simp [hp, Polynomial.eval_prod]
  refine ⟨fun _ => 1, fun x => p.eval x / x, fun n => if n = 0 then 1 else 0, fun n => p.coeff n,
    by simp, ?_, ?_, ?_⟩
  · have : p.coeff 0 = p.eval 0 := by simp [Polynomial.coeff_zero_eq_eval_zero]
    show p.coeff 0 ≠ 0
    rw [this, hev]
    simp only [zero_add]
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    have := hpos s hs
    simp; exact this.ne'
  · intro x hx
    constructor
    · have : (fun n : ℕ => (if n = 0 then (1:ℝ) else 0) * x ^ (n : ℝ)) = fun n => if n = 0 then 1 else 0 := by
        funext n
        by_cases h : n = 0 <;> simp [h]
      rw [this]
      exact hasSum_ite_eq 0 (1:ℝ)
    · have hx0 : x ≠ 0 := hx.1.ne'
      have h1 : (fun n : ℕ => p.coeff n * x ^ ((n : ℝ) - 1)) = fun n => p.coeff n * x ^ n / x := by
        funext n
        rw [Real.rpow_sub hx.1, Real.rpow_natCast, Real.rpow_one]
        ring
      rw [h1]
      have h2 : p.eval x / x = ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * x ^ n / x := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
      show HasSum _ (p.eval x / x)
      rw [h2]
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      have : p.coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        simp at hn; omega
      simp [this]
  · intro x hx
    have hx0 : x ≠ 0 := (hpos x hx).ne'
    show (1:ℝ) = p.eval x / x
    rw [hev, Finset.prod_eq_zero hx (sub_self x)]
    simp
    field_simp
