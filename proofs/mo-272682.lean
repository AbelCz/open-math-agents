import OMAStatements.S_mo_272682
import Mathlib

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_272682.main := by
  intro Ω _ P _ m B w hmeas hmarg s t hs ht
  have hL2 : ∀ i r, r ∈ Icc (0 : ℝ) 1 → MemLp (B i r) 2 P := by
    intro i r hr
    have h1 : MemLp id 2 (P.map (B i r)) := by
      rw [hmarg i r hr]; exact memLp_id_gaussianReal' 2 (by simp)
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hmeas i r).aemeasurable).mp h1
  have hmean : ∀ i r, r ∈ Icc (0 : ℝ) 1 → ∫ ω, B i r ω ∂P = 0 := by
    intro i r hr
    have h1 : ∫ x, x ∂(P.map (B i r)) = 0 := by
      rw [hmarg i r hr]; exact integral_id_gaussianReal
    have h2 := integral_map (μ := P) (φ := B i r) (f := fun x : ℝ => x) (hmeas i r).aemeasurable
      aestronglyMeasurable_id
    rw [h2] at h1
    exact h1
  have hWL : ∀ r, r ∈ Icc (0 : ℝ) 1 → ∀ i, MemLp (fun ω => w i r * B i r ω) 2 P :=
    fun r hr i => (hL2 i r hr).const_mul (w i r)
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => ((hL2 i s hs).integrable (by norm_num)).const_mul (w i s))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hmean i s hs, mul_zero]
  · rw [covariance_fun_sum_fun_sum (hWL s hs) (hWL t ht)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]; ring
  · intro hind hcov
    rw [covariance_fun_sum_fun_sum (hWL s hs) (hWL t ht)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [covariance_const_mul_left, covariance_const_mul_right, hcov i]; ring
    · intro j _ hji
      have hij : IndepFun (fun ω => (B i s ω, B i t ω)) (fun ω => (B j s ω, B j t ω)) P :=
        hind.indepFun hji.symm
      have h2 : IndepFun (B i s) (B j t) P :=
        hij.comp (φ := Prod.fst) (ψ := Prod.snd) measurable_fst measurable_snd
      rw [covariance_const_mul_left, covariance_const_mul_right,
        h2.covariance_eq_zero (hL2 i s hs) (hL2 j t ht)]
      ring
    · intro h; exact absurd (Finset.mem_univ i) h
