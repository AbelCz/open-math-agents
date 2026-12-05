import OMAStatements.S_mo_421001
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open OMA.S_mo_421001 MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by
  intro C T a hC ha
  have hA : ∀ t, HasDerivAt (A a) (a t) t := fun t =>
    (ha.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hAc : Continuous (A a) := continuous_iff_continuousAt.2 fun t => (hA t).continuousAt
  have hgc : Continuous (fun s => Real.exp (C * A a s)) := by fun_prop
  have hFeq : F C T a = fun t => -∫ s in T..t, Real.exp (C * A a s) := by
    funext t
    simp only [F]
    rw [intervalIntegral.integral_symm]
  have hF : ∀ t, HasDerivAt (F C T a) (-Real.exp (C * A a t)) t := by
    intro t
    rw [hFeq]
    exact (hgc.integral_hasStrictDerivAt T t).hasDerivAt.neg
  have hFpos : ∀ t, t < T → 0 < F C T a t := by
    intro t ht
    simp only [F]
    exact intervalIntegral.intervalIntegral_pos_of_pos (hgc.intervalIntegrable _ _)
      (fun s => Real.exp_pos _) ht
  have hFc : Continuous (F C T a) := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  refine ⟨?_, ?_⟩
  · intro t ht
    have hFt := hFpos t ht
    have hnum : HasDerivAt (fun t => Real.exp (C * A a t)) (Real.exp (C * A a t) * (C * a t)) t :=
      (((hA t).const_mul C).exp)
    have hden : HasDerivAt (fun t => C * F C T a t) (C * (-Real.exp (C * A a t))) t :=
      (hF t).const_mul C
    have := hnum.div hden (by positivity)
    refine this.congr_deriv ?_
    simp only [X]
    field_simp
    ring
  · have hT : F C T a T = 0 := by simp [F]
    have h1 : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (hFc.tendsto T).const_mul C
        rw [hT, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hC (hFpos t ht)
    have h2 : Tendsto (fun t => (C * F C T a t)⁻¹) (𝓝[<] T) atTop :=
      tendsto_inv_nhdsGT_zero.comp h1
    have h3 : Tendsto (fun t => Real.exp (C * A a t)) (𝓝[<] T) (𝓝 (Real.exp (C * A a T))) :=
      ((hgc.tendsto T)).mono_left nhdsWithin_le_nhds
    have h4 := h3.pos_mul_atTop (Real.exp_pos _) h2
    refine h4.congr' ?_
    filter_upwards with t
    simp [X, div_eq_mul_inv]
