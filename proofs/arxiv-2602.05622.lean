import OMAStatements.S_arxiv_2602_05622

-- Problem: Nonsmooth Nonconvex Optimization from Noisy Comparisons: Unbiased Gap Estimation and the Price of Preference Feedback
-- Upstream: formal-conjectures statements/arxiv-2602.05622.lean:0 (declaration OMA.S_arxiv_2602_05622.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma OMA.fab_hs (n : ℕ) : ((harmonic (n + 1) : ℚ) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
  rw [harmonic_succ]
  push_cast
  rw [one_div]

lemma OMA.fab_hb : ∀ n : ℕ, 0 ≤ ((harmonic n : ℚ) : ℝ) ∧ ((harmonic n : ℚ) : ℝ) ≤ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [OMA.fab_hs]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one h1]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have h3 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    push_cast
    constructor <;> linarith [ih.1, ih.2]

lemma OMA.fab_A (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasSum (fun n : ℕ => (1 - x) * x ^ (n + 1) * ((harmonic (n + 1) : ℚ) : ℝ)) (-Real.log (1 - x)) := by
  have hnn : ∀ n : ℕ, 0 ≤ (1 - x) * x ^ (n + 1) * ((harmonic (n + 1) : ℚ) : ℝ) := by
    intro n
    have := (OMA.fab_hb (n + 1)).1
    have : 0 ≤ 1 - x := by linarith
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hu := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_lt]; constructor <;> linarith)
  have hu' := hu.tendsto_sum_nat
  have hid : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 - x) * x ^ (n + 1) * ((harmonic (n + 1) : ℚ) : ℝ)
      = ∑ n ∈ Finset.range N, x ^ (n + 1) / ((n : ℝ) + 1) - x ^ (N + 1) * ((harmonic N : ℚ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, OMA.fab_hs]
      ring
  have hz : Filter.Tendsto (fun N : ℕ => x ^ (N + 1) * ((harmonic N : ℚ) : ℝ)) Filter.atTop (nhds 0) := by
    have h2 := (tendsto_self_mul_const_pow_of_lt_one h0.le h1).const_mul x
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 ?_ ?_
    · intro N
      have := (OMA.fab_hb N).1
      positivity
    · intro N
      have h3 := (OMA.fab_hb N).2
      have h4 : (0 : ℝ) ≤ x ^ (N + 1) := by positivity
      have h5 := mul_le_mul_of_nonneg_left h3 h4
      calc x ^ (N + 1) * ((harmonic N : ℚ) : ℝ) ≤ x ^ (N + 1) * (N : ℝ) := h5
        _ = x * ((N : ℝ) * x ^ N) := by ring
  have h6 := hu'.sub hz
  rw [sub_zero] at h6
  refine h6.congr ?_
  intro N
  exact (hid N).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_05622.main := by
  intro p α τ hp0 hp1 hαp hpα hα1 hτ
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 := OMA.fab_A p hp0 hp1
    have h2 := OMA.fab_A (1 - p) hq0 hq1
    have h3 := (h1.sub h2).mul_left τ
    have e : τ * (-Real.log (1 - p) - -Real.log (1 - (1 - p))) = τ * Real.log (p / (1 - p)) := by
      rw [Real.log_div hp0.ne' hq0.ne']
      have : 1 - (1 - p) = p := by ring
      rw [this]
      ring
    rw [e] at h3
    refine h3.congr_fun ?_
    intro n
    ring
  · have h1 := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left p
    have h2 := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (1 - p)
    have h3 := h1.add h2
    have e : p * (1 - p)⁻¹ + (1 - p) * (1 - (1 - p))⁻¹ = p / (1 - p) + (1 - p) / p := by
      have : 1 - (1 - p) = p := by ring
      rw [this, div_eq_mul_inv, div_eq_mul_inv]
    rw [e] at h3
    refine h3.congr_fun ?_
    intro n
    ring
  · have hβ : 0 < 1 - α := by linarith
    have h1 : 0 ≤ (p - (1 - α)) * (1 - p - (1 - α)) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - α) * ((p - (1 - α)) * (1 - p - (1 - α))) := mul_nonneg hβ.le h1
    have h3 : 0 ≤ (1 - α) * (1 - α) * (1 - 2 * (1 - α)) :=
      mul_nonneg (mul_nonneg hβ.le hβ.le) (by linarith)
    have h4 : p / (1 - p) + (1 - p) / p ≤ 1 / (1 - α) := by
      rw [div_add_div _ _ hq0.ne' hp0.ne', div_le_div_iff₀ (mul_pos hq0 hp0) hβ]
      nlinarith
    linarith
