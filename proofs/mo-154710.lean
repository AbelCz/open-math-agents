import OMAStatements.S_mo_154710
import Mathlib

open MeasureTheory Set

namespace Fab3

def Om : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.exp (-2 * p.1)}

noncomputable def u : ℝ × ℝ → ℝ := fun p => p.2 * Real.exp p.1

theorem Om_open : IsOpen Om := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.2 < Real.exp (-2 * p.1)} :=
    isOpen_lt continuous_snd (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem Om_conn : IsConnected Om := by
  have hc : IsConnected ((Ioi (0 : ℝ)) ×ˢ (Ioo (0 : ℝ) 1)) :=
    isConnected_Ioi.prod (isConnected_Ioo zero_lt_one)
  have himg : Om = (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp (-2 * q.1))) ''
      ((Ioi (0 : ℝ)) ×ˢ (Ioo (0 : ℝ) 1)) := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3⟩
      have he : 0 < Real.exp (-2 * p.1) := Real.exp_pos _
      refine ⟨(p.1, p.2 / Real.exp (-2 * p.1)), ⟨h1, div_pos h2 he, ?_⟩, ?_⟩
      · show p.2 / Real.exp (-2 * p.1) < 1
        rw [div_lt_one he]; exact h3
      · ext
        · rfl
        · show p.2 / Real.exp (-2 * p.1) * Real.exp (-2 * p.1) = p.2
          field_simp
    · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
      have he : 0 < Real.exp (-2 * q.1) := Real.exp_pos _
      refine ⟨h1, mul_pos h2 he, ?_⟩
      show q.2 * Real.exp (-2 * q.1) < Real.exp (-2 * q.1)
      have h1' : q.2 < 1 := h3
      nlinarith
  rw [himg]
  exact hc.image _ (by fun_prop : Continuous
    (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp (-2 * q.1)))).continuousOn

theorem Om_meas : MeasurableSet Om := Om_open.measurableSet

theorem Om_fin : volume Om < ⊤ := by
  have h : Om = regionBetween (fun _ : ℝ => (0 : ℝ)) (fun x : ℝ => Real.exp (-2 * x)) (Ioi 0) := by
    ext p; simp [Om, regionBetween]
  rw [h, Measure.volume_eq_prod, volume_regionBetween_eq_lintegral' measurable_const
    (by fun_prop) measurableSet_Ioi]
  have hint := exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 2)
  have := Integrable.lintegral_lt_top hint
  refine lt_of_le_of_lt (le_of_eq ?_) this
  refine lintegral_congr fun x => ?_
  simp

theorem bound_on {p : ℝ × ℝ} (hp : p ∈ Om) : ‖u p‖ ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := hp
  have he : 0 < Real.exp p.1 := Real.exp_pos _
  have hprod : Real.exp (-2 * p.1) * Real.exp p.1 = Real.exp (-p.1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlt : Real.exp (-p.1) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]; linarith
  rw [Real.norm_eq_abs, u, abs_of_pos (mul_pos h2 he)]
  nlinarith

theorem u_memLp : MemLp u 2 (volume.restrict Om) := by
  haveI : IsFiniteMeasure (volume.restrict Om) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Om_fin⟩
  refine MemLp.of_bound (by unfold u; fun_prop : Continuous u).aestronglyMeasurable 1 ?_
  exact (ae_restrict_iff' Om_meas).mpr (Filter.Eventually.of_forall fun p hp => bound_on hp)

theorem d1 (c : ℝ) : deriv (fun t : ℝ => c * Real.exp t) = fun t => c * Real.exp t := by
  funext t; simp

theorem lap_eq : (fun p : ℝ × ℝ =>
    iteratedDeriv 2 (fun t : ℝ => u (t, p.2)) p.1 +
    iteratedDeriv 2 (fun t : ℝ => u (p.1, t)) p.2) = u := by
  funext p
  have ha : iteratedDeriv 2 (fun t : ℝ => u (t, p.2)) p.1 = p.2 * Real.exp p.1 := by
    show iteratedDeriv 2 (fun t : ℝ => p.2 * Real.exp t) p.1 = _
    rw [iteratedDeriv_succ, iteratedDeriv_one, d1, d1]
  have hb : iteratedDeriv 2 (fun t : ℝ => u (p.1, t)) p.2 = 0 := by
    show iteratedDeriv 2 (fun t : ℝ => t * Real.exp p.1) p.2 = _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have : deriv (fun t : ℝ => t * Real.exp p.1) = fun _ => Real.exp p.1 := by
      funext t; simp
    rw [this]; simp
  rw [ha, hb, add_zero]; rfl

theorem mixed_eq : (fun p : ℝ × ℝ =>
    deriv (fun t : ℝ => deriv (fun s : ℝ => u (s, t)) p.1) p.2) = fun p => Real.exp p.1 := by
  funext p
  have h1 : (fun t : ℝ => deriv (fun s : ℝ => u (s, t)) p.1) = fun t => t * Real.exp p.1 := by
    funext t
    show deriv (fun s : ℝ => t * Real.exp s) p.1 = _
    rw [d1]
  rw [h1]; simp

def Rn (n : ℕ) : Set (ℝ × ℝ) := Ioo (n : ℝ) (n + 1) ×ˢ Ioo (0 : ℝ) (Real.exp (-2 * (n + 1)))

theorem Rn_sub (n : ℕ) : Rn n ⊆ Om := by
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨by linarith, h3, lt_of_lt_of_le h4 ?_⟩
  rw [Real.exp_le_exp]; linarith

theorem Rn_meas (n : ℕ) : MeasurableSet (Rn n) := measurableSet_Ioo.prod measurableSet_Ioo

theorem Rn_disj : Pairwise (Function.onFun Disjoint Rn) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  rintro p ⟨⟨h1, h2⟩, _⟩ ⟨⟨h3, h4⟩, _⟩
  have a : (n : ℝ) < m + 1 := by linarith
  have b : (m : ℝ) < n + 1 := by linarith
  have a' : n < m + 1 := by exact_mod_cast a
  have b' : m < n + 1 := by exact_mod_cast b
  omega

theorem Rn_int (n : ℕ) :
    ENNReal.ofReal (Real.exp (-2)) ≤ ∫⁻ p in Rn n, ENNReal.ofReal (Real.exp p.1 ^ 2) := by
  have hvol : volume (Rn n) = ENNReal.ofReal (Real.exp (-2 * (n + 1))) := by
    rw [Rn, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    simp
  calc ENNReal.ofReal (Real.exp (-2))
      = ENNReal.ofReal (Real.exp (2 * n)) * volume (Rn n) := by
        rw [hvol, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
    _ = ∫⁻ _ in Rn n, ENNReal.ofReal (Real.exp (2 * n)) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ p in Rn n, ENNReal.ofReal (Real.exp p.1 ^ 2) := by
        refine setLIntegral_mono' (Rn_meas n) fun p hp => ?_
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_nat_mul]
        rw [Real.exp_le_exp]
        have := hp.1.1
        push_cast; linarith

theorem not_mixed : ¬ MemLp (fun p : ℝ × ℝ => Real.exp p.1) 2 (volume.restrict Om) := by
  intro h
  have hI := Integrable.lintegral_lt_top h.integrable_sq
  set I := ∫⁻ p in Om, ENNReal.ofReal (Real.exp p.1 ^ 2) with hIdef
  have hc0 : ENNReal.ofReal (Real.exp (-2)) ≠ 0 := by
    simp [Real.exp_pos]
  have hbound : ∀ N : ℕ, (N : ENNReal) * ENNReal.ofReal (Real.exp (-2)) ≤ I := by
    intro N
    have hsub : (⋃ n ∈ Finset.range N, Rn n) ⊆ Om :=
      Set.iUnion₂_subset fun n _ => Rn_sub n
    calc (N : ENNReal) * ENNReal.ofReal (Real.exp (-2))
        = ∑ n ∈ Finset.range N, ENNReal.ofReal (Real.exp (-2)) := by simp
      _ ≤ ∑ n ∈ Finset.range N, ∫⁻ p in Rn n, ENNReal.ofReal (Real.exp p.1 ^ 2) :=
          Finset.sum_le_sum fun n _ => Rn_int n
      _ = ∫⁻ p in ⋃ n ∈ Finset.range N, Rn n, ENNReal.ofReal (Real.exp p.1 ^ 2) :=
          (lintegral_biUnion_finset (fun n _ m _ hnm => Rn_disj hnm)
            (fun n _ => Rn_meas n) _).symm
      _ ≤ I := lintegral_mono_set hsub
  have hdiv : I / ENNReal.ofReal (Real.exp (-2)) ≠ ⊤ :=
    (ENNReal.div_lt_top hI.ne hc0).ne
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hdiv
  have := hbound N
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)] at this
  exact absurd hN (not_lt.mpr this)

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_154710.main := by
  refine ⟨Fab3.Om, Fab3.u, Fab3.Om_open, Fab3.Om_conn, ?_, Fab3.u_memLp, ?_, ?_⟩
  · unfold Fab3.u; fun_prop
  · rw [Fab3.lap_eq]; exact Fab3.u_memLp
  · rw [Fab3.mixed_eq]; exact Fab3.not_mixed
