import OMAStatements.S_mo_86097
import Mathlib

open OMA.S_mo_86097 Filter Topology

namespace Son18

noncomputable def L (a : cesaroSpace) : ℝ := limUnder atTop (fun n => (cesaroMean a.1 n : ℝ))

theorem L_spec (a : cesaroSpace) :
    Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (𝓝 (L a)) := tendsto_nhds_limUnder a.2

theorem L_add (a b : cesaroSpace) : L (a + b) = L a + L b := by
  have hadd : (fun n => (cesaroMean (a + b).1 n : ℝ)) =
      fun n => (cesaroMean a.1 n : ℝ) + (cesaroMean b.1 n : ℝ) := by
    ext n; simp [cesaroMean, Finset.sum_add_distrib, add_div]
  have h1 := L_spec (a + b)
  rw [hadd] at h1
  exact tendsto_nhds_unique h1 ((L_spec a).add (L_spec b))

theorem L_smul (c : ℚ) (a : cesaroSpace) : L (c • a) = (c : ℝ) * L a := by
  have hsmul : (fun n => (cesaroMean (c • a).1 n : ℝ)) =
      fun n => (c : ℝ) * (cesaroMean a.1 n : ℝ) := by
    ext n; simp [cesaroMean, ← Finset.mul_sum, mul_div_assoc]
  have h1 := L_spec (c • a)
  rw [hsmul] at h1
  exact tendsto_nhds_unique h1 ((L_spec a).const_mul (c : ℝ))

noncomputable def ell : cesaroSpace →ₗ[ℚ] ℝ where
  toFun := L
  map_add' := L_add
  map_smul' c a := by simp [L_smul, Rat.smul_def]

theorem ell_apply (a : cesaroSpace) : ell a = L a := rfl

theorem L_eq_of_tendsto (a : cesaroSpace) (r : ℝ)
    (h : Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (𝓝 r)) : L a = r :=
  tendsto_nhds_unique (L_spec a) h

theorem ell_surj : Function.Surjective ell := by
  intro r
  have hd : r ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
    rw [Rat.denseRange_cast.closure_eq]; trivial
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp hd
  choose q hq using hu
  have hq' : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 r) := by
    simpa [hq] using hut
  have hmean : Tendsto (fun n => (cesaroMean q n : ℝ)) atTop (𝓝 r) := by
    have := (hq'.cesaro).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp [cesaroMean, div_eq_inv_mul]
  refine ⟨⟨q, r, hmean⟩, ?_⟩
  exact L_eq_of_tendsto _ r hmean

def seqA (x : ℕ → Bool) (n : ℕ) : ℚ :=
  let v : ℚ := if x (Nat.unpair (n / 2)).1 then 1 else 0
  if n % 2 = 0 then v else -v

theorem seqA_even (x : ℕ → Bool) (m : ℕ) :
    seqA x (2 * m) = if x (Nat.unpair m).1 then 1 else 0 := by
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  simp [seqA, h1, h2]

theorem seqA_odd (x : ℕ → Bool) (m : ℕ) :
    seqA x (2 * m + 1) = -(if x (Nat.unpair m).1 then 1 else 0) := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [seqA, h1, h2]

theorem sum_even (x : ℕ → Bool) (m : ℕ) : ∑ k ∈ Finset.range (2 * m), seqA x k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      seqA_even, seqA_odd]
    ring

theorem sum_bound (x : ℕ → Bool) (n : ℕ) : |∑ k ∈ Finset.range n, seqA x k| ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [sum_even]; simp
  · rw [Finset.sum_range_succ, sum_even, seqA_even]
    split_ifs <;> simp

theorem mean_tendsto (x : ℕ → Bool) :
    Tendsto (fun n => (cesaroMean (seqA x) n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hb := sum_bound x (n + 1)
  have hb' : |((∑ k ∈ Finset.range (n + 1), seqA x k : ℚ) : ℝ)| ≤ 1 := by
    have : |((∑ k ∈ Finset.range (n + 1), seqA x k : ℚ) : ℝ)| =
        ((|∑ k ∈ Finset.range (n + 1), seqA x k| : ℚ) : ℝ) := by push_cast; rfl
    rw [this]; exact_mod_cast hb
  rw [Real.norm_eq_abs]
  have : (cesaroMean (seqA x) n : ℝ) =
      ((∑ k ∈ Finset.range (n + 1), seqA x k : ℚ) : ℝ) / ((n : ℝ) + 1) := by
    simp [cesaroMean]
  rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

noncomputable def A (x : ℕ → Bool) : cesaroSpace := ⟨seqA x, 0, mean_tendsto x⟩

theorem L_A (x : ℕ → Bool) : L (A x) = 0 := L_eq_of_tendsto _ _ (mean_tendsto x)

theorem diff_limit_zero (x y : ℕ → Bool) (l : ℝ)
    (h : Tendsto (fun n => ((seqA x n - seqA y n : ℚ) : ℝ)) atTop (𝓝 l)) : l = 0 := by
  have h2 : Tendsto (fun m => ((seqA x (2 * m) - seqA y (2 * m) : ℚ) : ℝ)) atTop (𝓝 l) :=
    h.comp (tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id)
  have h3 : Tendsto (fun m => ((seqA x (2 * m + 1) - seqA y (2 * m + 1) : ℚ) : ℝ)) atTop (𝓝 l) :=
    h.comp (tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id)
  have h4 : Tendsto (fun m => ((seqA x (2 * m + 1) - seqA y (2 * m + 1) : ℚ) : ℝ)) atTop (𝓝 (-l)) := by
    have := h2.neg
    refine this.congr fun m => ?_
    rw [seqA_even, seqA_even, seqA_odd, seqA_odd]
    push_cast; ring
  have := tendsto_nhds_unique h3 h4
  linarith

theorem diff_not_zero (x y : ℕ → Bool) (hne : x ≠ y)
    (h : Tendsto (fun n => ((seqA x n - seqA y n : ℚ) : ℝ)) atTop (𝓝 0)) : False := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 2) (by norm_num)
  have := hN (2 * Nat.pair j N) (by have := Nat.right_le_pair j N; omega)
  rw [seqA_even, seqA_even, Nat.unpair_pair] at this
  simp only [Real.dist_eq, sub_zero] at this
  cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hj this <;> norm_num at this

theorem kerQ : ell.ker = cesaroZeroSubmodule := by
  ext a
  simp only [LinearMap.mem_ker, ell_apply]
  constructor
  · intro h
    have := L_spec a
    rw [h] at this
    exact this
  · intro h
    exact L_eq_of_tendsto a 0 h

end Son18

open Son18 in
theorem OMA.solution : type_of% @OMA.S_mo_86097.main := by
  haveI : Uncountable (ℕ → Bool) := by
    refine ⟨fun hc => ?_⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hf (fun m => !(f m m))
    have := congrFun hn n
    simp at this
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(Submodule.quotEquivOfEq cesaroZeroSubmodule ell.ker kerQ.symm).trans
      (ell.quotKerEquivOfSurjective ell_surj), fun a => ?_⟩
    simp only [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk, ell_apply]
    exact L_spec a
  · have hle : nullSeqSubmodule ≤ ell.ker := by
      intro a ha
      rw [LinearMap.mem_ker, ell_apply]
      apply L_eq_of_tendsto
      have := (ha.cesaro).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp [cesaroMean, div_eq_inv_mul]
    refine ⟨nullSeqSubmodule.liftQ ell hle, ?_, ?_, ?_⟩
    · intro r
      obtain ⟨a, ha⟩ := ell_surj r
      exact ⟨Submodule.Quotient.mk a, by rw [Submodule.liftQ_apply]; exact ha⟩
    · refine Function.Injective.uncountable
        (f := fun x : ℕ → Bool => (⟨Submodule.Quotient.mk (A x), by
          rw [LinearMap.mem_ker, Submodule.liftQ_apply, ell_apply, L_A]⟩ :
          LinearMap.ker (nullSeqSubmodule.liftQ ell hle))) ?_
      intro x y hxy
      by_contra hne
      have h1 : (Submodule.Quotient.mk (A x) : cesaroSpace ⧸ nullSeqSubmodule) =
          Submodule.Quotient.mk (A y) := congrArg Subtype.val hxy
      rw [Submodule.Quotient.eq] at h1
      apply diff_not_zero x y hne
      have : Tendsto (fun n => (((A x - A y).1 n : ℚ) : ℝ)) atTop (𝓝 0) := h1
      simpa [A] using this
    · intro a
      rw [Submodule.liftQ_apply, ell_apply]
      exact L_spec a
  · refine Function.Injective.uncountable
      (f := fun x : ℕ → Bool => (Submodule.Quotient.mk (A x) : cesaroSpace ⧸ cauchySubmodule)) ?_
    intro x y hxy
    by_contra hne
    rw [Submodule.Quotient.eq] at hxy
    obtain ⟨l, hl⟩ := hxy
    have hl' : Tendsto (fun n => ((seqA x n - seqA y n : ℚ) : ℝ)) atTop (𝓝 l) := by
      simpa [A] using hl
    have := diff_limit_zero x y l hl'
    subst this
    exact diff_not_zero x y hne hl'
