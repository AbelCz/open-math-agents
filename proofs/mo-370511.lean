import OMAStatements.S_mo_370511
import Mathlib

namespace Son370511
open OMA.S_mo_370511
open scoped ArithmeticFunction.Moebius

noncomputable def egf (f : ℕ → ℚ) : PowerSeries ℚ := PowerSeries.mk fun k => f k / k.factorial

lemma egf_split (f g : ℕ → ℚ) (k : ℕ) :
    split f g k / k.factorial = PowerSeries.coeff k (egf f * egf g) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, split,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs : s ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  have h := Nat.choose_mul_factorial_mul_factorial hs
  have h' : (k.choose s : ℚ) * s.factorial * (k - s).factorial = k.factorial := by exact_mod_cast h
  simp only [egf, PowerSeries.coeff_mk]
  have : (s.factorial : ℚ) ≠ 0 := by positivity
  have : ((k - s).factorial : ℚ) ≠ 0 := by positivity
  have : (k.factorial : ℚ) ≠ 0 := by positivity
  have hch : (k.choose s : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  rw [← h']
  field_simp

lemma egf_split_eq (f g : ℕ → ℚ) : egf (split f g) = egf f * egf g := by
  ext k
  simp only [egf, PowerSeries.coeff_mk]
  exact egf_split f g k

lemma egf_lists (f : ℕ → ℚ) (j : ℕ) : egf (lists f j) = egf f ^ j := by
  induction j with
  | zero =>
    ext k
    simp [egf, lists, PowerSeries.coeff_one]
    split_ifs <;> simp_all
  | succ j ih =>
    rw [pow_succ, ← ih, ← egf_split_eq]
    rfl

lemma X_dvd_pow_coeff (c : PowerSeries ℚ) (hc : PowerSeries.constantCoeff c = 0) (j r : ℕ)
    (h : r < j) (g : PowerSeries ℚ) : PowerSeries.coeff r (c ^ j * g) = 0 := by
  obtain ⟨u, hu⟩ := (PowerSeries.X_dvd_iff.2 hc)
  rw [hu, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

lemma egf_first (e : ℚ) : egf (firstBlock e) = gap e := by
  ext k
  rcases k with _ | k
  · simp [egf, firstBlock, gap]
  · simp [egf, firstBlock, gap, PowerSeries.coeff_one]
    ring

lemma egf_dist (e : ℚ) : egf (distinguished e) = removeT (gap e) := by
  ext k
  simp only [egf, distinguished, removeT, PowerSeries.coeff_mk, gap, map_sub, PowerSeries.coeff_one,
    Nat.add_one_ne_zero, if_false, zero_sub, Nat.factorial_succ]
  push_cast
  have : (k.factorial : ℚ) ≠ 0 := by positivity
  have : (k + 1 : ℚ) ≠ 0 := by positivity
  field_simp
  ring

lemma egf_corr (d : ℚ) (hd : d ≠ 0) :
    egf (correctionBlock d) = 1 - PowerSeries.C d⁻¹ * removeT (gap d) := by
  ext k
  rcases k with _ | k
  · simp [egf, correctionBlock, removeT, gap, hd]
  · simp only [egf, correctionBlock, removeT, gap, PowerSeries.coeff_mk, map_sub,
      PowerSeries.coeff_one, PowerSeries.coeff_C_mul, Nat.add_one_ne_zero, if_false,
      Nat.factorial_succ]
    simp
    push_cast
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    have : (k + 1 : ℚ) ≠ 0 := by positivity
    have : (k + 1 + 1 : ℚ) ≠ 0 := by positivity
    field_simp
    ring

lemma mul_congr {k : ℕ} {f f' g g' : PowerSeries ℚ}
    (hf : ∀ r ≤ k, PowerSeries.coeff r f = PowerSeries.coeff r f')
    (hg : ∀ r ≤ k, PowerSeries.coeff r g = PowerSeries.coeff r g') :
    ∀ r ≤ k, PowerSeries.coeff r (f * g) = PowerSeries.coeff r (f' * g') := by
  intro r hr
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

lemma gap_const (e : ℚ) : PowerSeries.constantCoeff (gap e) = 0 := by
  simp [gap]

lemma coeff_lists (f : ℕ → ℚ) (j r : ℕ) :
    lists f j r / r.factorial = PowerSeries.coeff r (egf f ^ j) := by
  rw [← egf_lists]; simp [egf]

lemma egf_P (e : ℚ) (m : ℤ) (k : ℕ) : ∀ r ≤ k,
    PowerSeries.coeff r (egf (fun r => ∑ j ∈ Finset.range (k+1),
      lists (firstBlock e) j r / ((j+1 : ℕ) : ℚ)^m)) =
    PowerSeries.coeff r (polylogFactor m (gap e)) := by
  intro r hr
  simp only [egf, polylogFactor, PowerSeries.coeff_mk, Finset.sum_div]
  have : ∀ j ∈ Finset.range (k+1), lists (firstBlock e) j r / ((j+1 : ℕ) : ℚ)^m / r.factorial =
      PowerSeries.coeff r (gap e ^ j) / ((j+1 : ℕ) : ℚ)^m := by
    intro j _
    rw [div_right_comm, coeff_lists, egf_first]
  rw [Finset.sum_congr rfl this]
  refine (Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)).symm
  · simp at hj ⊢; omega
  · have : PowerSeries.coeff r (gap e ^ j * 1) = 0 :=
      X_dvd_pow_coeff _ (gap_const e) j r (by simp at hj; omega) 1
    rw [mul_one] at this
    rw [this, zero_div]

lemma egf_C (d : ℚ) (hd : d ≠ 0) (k : ℕ) : ∀ r ≤ k,
    PowerSeries.coeff r (egf (fun r => (∑ h ∈ Finset.range (k+1),
      lists (correctionBlock d) h r) / d)) =
    PowerSeries.coeff r (removeT (gap d))⁻¹ := by
  intro r hr
  set R := removeT (gap d) with hR
  set c := egf (correctionBlock d) with hc
  have hRc : PowerSeries.constantCoeff R = d := by
    simp [hR, removeT, gap, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h1c : 1 - c = PowerSeries.C d⁻¹ * R := by
    rw [hc, egf_corr d hd]; ring
  have hc0 : PowerSeries.constantCoeff c = 0 := by
    have : PowerSeries.constantCoeff (1 - c) = 1 := by
      rw [h1c]; simp [hRc, hd]
    simpa using this
  set W := ∑ h ∈ Finset.range (k+1), c ^ h with hW
  have hgeo : W * (1 - c) = 1 - c ^ (k+1) := geom_sum_mul_neg c (k+1)
  have hWd : PowerSeries.C d⁻¹ * W = (1 - c ^ (k+1)) * R⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by rw [hRc]; exact hd), ← hgeo, h1c]; ring
  have hlhs : PowerSeries.coeff r (egf (fun r => (∑ h ∈ Finset.range (k+1),
      lists (correctionBlock d) h r) / d)) = PowerSeries.coeff r (PowerSeries.C d⁻¹ * W) := by
    simp only [egf, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, hW, map_sum]
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← coeff_lists]; ring
  rw [hlhs, hWd, sub_mul, one_mul, map_sub,
    X_dvd_pow_coeff c hc0 (k+1) r (by omega) R⁻¹, sub_zero]

lemma countOne_eq (m : ℤ) (e d : ℚ) (hd : d ≠ 0) (k : ℕ) :
    countOne m e d k = k.factorial * PowerSeries.coeff k (divisorSeries m e d) := by
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  have key : countOne m e d k / k.factorial = PowerSeries.coeff k (divisorSeries m e d) := by
    rw [countOne, egf_split, egf_split_eq]
    have h1 : ∀ r ≤ k, PowerSeries.coeff r (egf (distinguished e)) =
        PowerSeries.coeff r (removeT (gap e)) := fun r _ => by rw [egf_dist]
    have h2 := mul_congr h1 (egf_P e m k)
    have h3 := mul_congr h2 (egf_C d hd k)
    exact h3 k le_rfl
  rw [← key]
  field_simp

end Son370511

open OMA.S_mo_370511 in
theorem OMA.solution : type_of% @OMA.S_mo_370511.main := by
  intro m n k hn
  have : ∀ d ∈ n.divisors, countOne m ((ArithmeticFunction.moebius d : ℤ) : ℚ) d k =
      (k.factorial : ℚ) * PowerSeries.coeff k (divisorSeries m ((ArithmeticFunction.moebius d : ℤ) : ℚ) d) := fun d hd =>
    Son370511.countOne_eq m _ _ (Nat.cast_ne_zero.2 (Nat.pos_of_mem_divisors hd).ne') k
  rw [Finset.sum_congr rfl this, labels, generatingSeries, map_sum, Finset.mul_sum]
