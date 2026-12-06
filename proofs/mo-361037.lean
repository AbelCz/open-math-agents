import OMAStatements.S_mo_361037

open MeasureTheory Set

lemma son52_Lm (f w1 wk r : ℝ → ℝ)
    (hZ : (∫ x, f x * w1 x ∂(volume.restrict (Ioo (0 : ℝ) 1))) ≠ 0)
    (hr : ∀ x ∈ Ioo (0 : ℝ) 1, w1 x * r x = wk x) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (f s * wk s) / (∫ x, f x * wk x ∂(volume.restrict (Ioo (0 : ℝ) 1))) =
      ((f s * w1 s) / (∫ x, f x * w1 x ∂(volume.restrict (Ioo (0 : ℝ) 1))) * r s) /
        ∫ x, ((f x * w1 x) / (∫ x, f x * w1 x ∂(volume.restrict (Ioo (0 : ℝ) 1))) * r x)
          ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
  set Z := ∫ x, f x * w1 x ∂(volume.restrict (Ioo (0 : ℝ) 1)) with hZdef
  have hae : (fun x => (f x * w1 x) / Z * r x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x => (f x * wk x) / Z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← hr x hx]; ring
  rw [integral_congr_ae hae, integral_div]
  have h1 : (f s * w1 s) / Z * r s = (f s * wk s) / Z := by
    rw [← hr s hs]; ring
  rw [h1]
  set I := ∫ x, f x * wk x ∂(volume.restrict (Ioo (0 : ℝ) 1))
  rw [div_div_div_cancel_right₀ hZ]

theorem OMA.solution : type_of% @OMA.S_mo_361037.main := by
  intro f μ normalize post poisson binomial
  refine ⟨?_, ?_⟩
  · intro lam k hlam hZ s hs
    refine son52_Lm f (poisson lam 1) (poisson lam k) (fun x => x ^ k / x) hZ ?_ s hs
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    simp only [poisson]
    field_simp
  · intro n k hn hk hZ s hs
    refine son52_Lm f (binomial n 1) (binomial n k)
      (fun x => x ^ k * (1 - x) ^ (n - k) / (x * (1 - x) ^ (n - 1))) hZ ?_ s hs
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : (1 - x) ≠ 0 := by have := hx.2; linarith
    simp only [binomial]
    field_simp
