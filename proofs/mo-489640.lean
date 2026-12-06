import OMAStatements.S_mo_489640

-- Problem: Convergence of local stable manifolds in the non-smooth case
-- Upstream: formal-conjectures statements/mo-489640.lean:0 (declaration OMA.S_mo_489640.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped ContDiff in
open Filter Topology OMA.S_mo_489640 in
theorem OMA.solution : type_of% @OMA.S_mo_489640.main := by
  let m : ℕ → ℝ := fun n => -(1 + (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 2))
  let h : ℕ → ℝ → ℝ := fun n x => x ^ 2 / (x ^ 2 + 1 / ((n : ℝ) + 1))
  let F : ℕ → Plane → Plane := fun n p => (m n * p.1, h n p.1)
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hden : ∀ (n : ℕ) (x : ℝ), x ^ 2 + 1 / ((n : ℝ) + 1) ≠ 0 := fun n x => by
    have := hpos n; positivity
  have hh0 : ∀ n, h n 0 = 0 := fun n => by simp [h]
  have hcont : ∀ n, Continuous (h n) := fun n => by
    refine Continuous.div (by fun_prop) (by fun_prop) (hden n)
  have hmeven : ∀ n : ℕ, |m (2 * n)| < 1 := by
    intro n
    have e : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    have key : m (2 * n) = -(1 - 1 / ((2 * n : ℕ) + 2 : ℝ)) := by
      simp only [m, e]; ring
    have h0 : (0 : ℝ) < 1 / ((2 * n : ℕ) + 2 : ℝ) := by positivity
    have h1 : 1 / ((2 * n : ℕ) + 2 : ℝ) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by positivity
      linarith
    rw [key, abs_lt]
    constructor <;> linarith
  have hmodd : ∀ n : ℕ, 1 ≤ |m (2 * n + 1)| := by
    intro n
    have e : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by rw [pow_succ, pow_succ, pow_mul]; simp
    have key : m (2 * n + 1) = -(1 + 1 / ((2 * n + 1 : ℕ) + 2 : ℝ)) := by
      simp only [m, e]
    have h0 : (0 : ℝ) < 1 / ((2 * n + 1 : ℕ) + 2 : ℝ) := by positivity
    rw [key, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hmlt : ∀ n, m n < 0 := by
    intro n
    simp only [m]
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : |(-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 2)| ≤ 1 / 2 := by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos h2]
      apply (div_le_div_iff₀ h2 (by norm_num)).2
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have := (abs_le.1 h3).1
    linarith
  have hmtend : Tendsto m atTop (𝓝 (-1)) := by
    have hs : Tendsto (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < n + 2)]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have := (tendsto_const_nhds (x := (1 : ℝ))).add hs
    have := this.neg
    simpa [m] using this
  have hhtend : ∀ x : ℝ, Tendsto (fun n => h n x) atTop (𝓝 (if x = 0 then 0 else 1)) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [h]
    · simp only [hx, if_false, h]
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      have h1 : Tendsto (fun n : ℕ => x ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x ^ 2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      have := (tendsto_const_nhds (x := x ^ 2)).div h1 (by simpa using hx2)
      have h3 : x ^ 2 / (x ^ 2 + 0) = 1 := by simp [hx2]
      rw [h3] at this
      exact this.congr (fun n => rfl)
  have hiter : ∀ n k (p : Plane), (F n)^[k + 1] p = (m n ^ (k + 1) * p.1, h n (m n ^ k * p.1)) := by
    intro n k
    induction k with
    | zero => intro p; simp [F]
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply', ih]
      simp only [F]
      congr 1
      ring
  have hxtend : ∀ n (x : ℝ), |m n| < 1 → Tendsto (fun k : ℕ => m n ^ k * x) atTop (𝓝 0) := by
    intro n x hlt
    have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const x
    simpa using this
  have hstab_even : ∀ n (p : Plane), |m n| < 1 → Tendsto (fun k : ℕ => (F n)^[k] p) atTop (𝓝 0) := by
    intro n p hlt
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [hiter]
    have h1 := (hxtend n p.1 hlt).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k : ℕ => h n (m n ^ k * p.1)) atTop (𝓝 0) := by
      have := ((hcont n).tendsto 0).comp (hxtend n p.1 hlt)
      rw [hh0] at this
      exact this
    exact h1.prodMk_nhds h2
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hd : ContDiff ℝ ∞ (h n) :=
      ContDiff.div (by fun_prop) (by fun_prop) (hden n)
    exact (contDiff_const.mul contDiff_fst).prodMk (hd.comp contDiff_fst)
  · intro p
    refine Tendsto.prodMk_nhds ?_ (hhtend p.1)
    have := hmtend.mul_const p.1
    simpa using this
  · intro hc
    have hseq : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))) atTop (𝓝 (0 : Plane)) := by
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    have h1 := (hc.tendsto.comp hseq)
    have h2 : Tendsto (fun k : ℕ => (limitMap ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))).2) atTop (𝓝 (limitMap 0).2) :=
      (continuous_snd.tendsto _).comp h1
    have h3 : (fun k : ℕ => (limitMap ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))).2) = fun _ => (1 : ℝ) := by
      funext k
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp [limitMap, hk]
    rw [h3] at h2
    have h4 : (limitMap 0).2 = 0 := by simp [limitMap]
    rw [h4] at h2
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)
  · intro p
    constructor
    · intro hp
      have h1 := congrArg Prod.fst hp
      simp only [limitMap] at h1
      have hx : p.1 = 0 := by linarith
      have h2 := congrArg Prod.snd hp
      simp only [limitMap, hx, if_true] at h2
      exact Prod.ext hx h2.symm
    · rintro rfl
      simp [limitMap]
  · intro n p
    constructor
    · intro hp
      have h1 := congrArg Prod.fst hp
      simp only [F] at h1
      have hx : p.1 = 0 := by
        have := hmlt n
        nlinarith [sq_nonneg p.1]
      have h2 := congrArg Prod.snd hp
      simp only [F, hx, hh0] at h2
      exact Prod.ext hx h2.symm
    · rintro rfl
      simp [F, hh0]
  · intro n
    ext p
    simp only [stable, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact hstab_even _ p (hmeven n)
  · intro n
    ext p
    simp only [stable, Set.mem_setOf_eq]
    constructor
    · intro hs
      by_contra hx
      have h1 := (continuous_fst.tendsto (0 : Plane)).comp ((tendsto_add_atTop_iff_nat 1).2 hs)
      simp only [Function.comp_def, hiter] at h1
      have h2 := (continuous_abs.tendsto ((0 : Plane).1)).comp h1
      have hxp : 0 < |p.1| := abs_pos.2 hx
      have h3 := h2.eventually (gt_mem_nhds (by simpa using hxp : |(0 : Plane).1| < |p.1|))
      obtain ⟨k, hk⟩ := h3.exists
      simp only [Function.comp_def, abs_mul, abs_pow] at hk
      have : 1 ≤ |m (2 * n + 1)| ^ (k + 1) := one_le_pow₀ (hmodd n)
      nlinarith
    · intro hx
      rw [← tendsto_add_atTop_iff_nat 1]
      simp only [hiter, hx, mul_zero, hh0]
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => ((0 : ℝ), (0 : ℝ))) atTop (𝓝 ((0 : ℝ), (0 : ℝ))))
