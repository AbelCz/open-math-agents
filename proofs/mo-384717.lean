import OMAStatements.S_mo_384717

-- Problem: Properness of real analytic maps?
-- Upstream: formal-conjectures statements/mo-384717.lean:0 (declaration OMA.S_mo_384717.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open Set Filter OMA.S_mo_384717

lemma son44_bound {n : ℕ} (q : ContinuousMultilinearMap ℝ (fun _ : Fin k => Domain n) ℝ)
    (x : Domain n) : |q (fun _ => x)| ≤ ‖q‖ * ‖x‖ ^ k := by
  have := q.le_opNorm (fun _ => x)
  simpa [Finset.prod_const] using this

theorem OMA.solution : type_of% @OMA.S_mo_384717.main := by
  intro n f p d c hd hc hf hsum hdom hpos
  have hcont : Continuous f := continuousOn_univ.mp hf.continuousOn
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨hcont, ?_⟩
  -- lower bound
  set A : ℝ := ∑ k ∈ Finset.range d, ‖p k‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => norm_nonneg _
  have key : ∀ x : Domain n, 1 ≤ ‖x‖ → c * ‖x‖ ^ d - A * ‖x‖ ^ (d - 1) ≤ f x := by
    intro x hx
    have h1 : ∑ k ∈ Finset.range (d + 1), p k (fun _ => x) ≤ f x := by
      refine sum_le_hasSum (Finset.range (d + 1)) (fun k hk => ?_) (hsum x)
      have : d < k := by simpa using hk
      exact hpos k this x
    rw [Finset.sum_range_succ] at h1
    have h2 : -(A * ‖x‖ ^ (d - 1)) ≤ ∑ k ∈ Finset.range d, p k (fun _ => x) := by
      have : |∑ k ∈ Finset.range d, p k (fun _ => x)| ≤ A * ‖x‖ ^ (d - 1) := by
        calc |∑ k ∈ Finset.range d, p k (fun _ => x)|
            ≤ ∑ k ∈ Finset.range d, |p k (fun _ => x)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range d, ‖p k‖ * ‖x‖ ^ (d - 1) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk' : k ≤ d - 1 := by have := Finset.mem_range.mp hk; omega
              calc |p k (fun _ => x)| ≤ ‖p k‖ * ‖x‖ ^ k := son44_bound _ _
                _ ≤ ‖p k‖ * ‖x‖ ^ (d - 1) := by
                    gcongr
          _ = A * ‖x‖ ^ (d - 1) := by rw [hA, Finset.sum_mul]
      linarith [neg_abs_le (∑ k ∈ Finset.range d, p k (fun _ => x))]
    have h3 := hdom x
    linarith
  have hT : Tendsto f (cocompact (Domain n)) atTop := by
    have hn : Tendsto (fun x : Domain n => ‖x‖) (cocompact (Domain n)) atTop :=
      tendsto_norm_cocompact_atTop
    have hg : Tendsto (fun r : ℝ => c / 2 * r ^ d) atTop atTop :=
      (tendsto_pow_atTop hd.ne').const_mul_atTop (by positivity)
    have hg' := hg.comp hn
    refine tendsto_atTop_mono' _ ?_ hg'
    have h1 : ∀ᶠ x : Domain n in cocompact (Domain n), max 1 (2 * A / c) ≤ ‖x‖ :=
      hn.eventually_ge_atTop _
    filter_upwards [h1] with x hx
    have hx1 : 1 ≤ ‖x‖ := le_trans (le_max_left _ _) hx
    have hx2 : 2 * A / c ≤ ‖x‖ := le_trans (le_max_right _ _) hx
    have hk := key x hx1
    have hpow : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : A ≤ c / 2 * ‖x‖ := by
      have : 2 * A ≤ c * ‖x‖ := by
        have := mul_le_mul_of_nonneg_left hx2 hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      linarith
    have h4 : A * ‖x‖ ^ (d - 1) ≤ c / 2 * ‖x‖ * ‖x‖ ^ (d - 1) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    simp only [Function.comp]
    rw [hpow] at hk ⊢
    nlinarith
  exact hT.mono_right atTop_le_cocompact
