import OMAStatements.S_mo_447497
import Mathlib

namespace Fab3
open Filter Topology

theorem freq_roots (d : ℂ → ℂ) (hroot : ∀ (ζ : ℂ) (N : ℕ), ζ ^ (N + 1) = 1 → d ζ = 0) :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), d z = 0 := by
  have hprim : ∀ N : ℕ, IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((N + 2 : ℕ) : ℂ)))
      (N + 2) := fun N => Complex.isPrimitiveRoot_exp (N + 2) (by omega)
  have hr : Tendsto (fun N : ℕ => (2 * Real.pi) / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 2).mpr (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi))
  have hc : Tendsto (fun N : ℕ => Complex.exp ((((2 * Real.pi) / ((N + 2 : ℕ) : ℝ) : ℝ) : ℂ) *
      Complex.I)) atTop (𝓝 1) := by
    have h1 := ((Complex.continuous_ofReal.tendsto 0).comp hr).mul_const Complex.I
    have h2 := (Complex.continuous_exp.tendsto _).comp h1
    simpa [Function.comp_def] using h2
  have ht : Tendsto (fun N : ℕ => Complex.exp (2 * Real.pi * Complex.I / ((N + 2 : ℕ) : ℂ)))
      atTop (𝓝 1) := by
    refine hc.congr (fun N => ?_)
    congr 1
    push_cast
    ring
  have htend : Tendsto (fun N : ℕ => Complex.exp (2 * Real.pi * Complex.I / ((N + 2 : ℕ) : ℂ)))
      atTop (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall (fun N => (hprim N).ne_one (by omega))⟩
  exact htend.frequently
    (Eventually.of_forall (fun N => hroot _ (N + 1) (hprim N).pow_eq_one)).frequently

end Fab3

open OMA.S_mo_447497 in
theorem OMA.solution : type_of% @OMA.S_mo_447497.main := by
  intro n f g hf hg h0 k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk z hz
    by_cases hk0 : k = 0
    · subst hk0; exact h0 z hz
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    obtain ⟨hfa, hf1, hfk1, hfm, hfc⟩ := hf
    obtain ⟨hga, hg1, hgk1, hgm, hgc⟩ := hg
    have hd_mul : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 →
        f k (z * w) - g k (z * w) = f 0 z * (f k w - g k w) + (f k z - g k z) * f 0 w := by
      intro z w hz hw
      rw [hfc k hkpos hk z w hz hw, hgc k hkpos hk z w hz hw]
      have hs : ∑ j ∈ Finset.Ioo 0 k, f j z * f (k - j) w =
          ∑ j ∈ Finset.Ioo 0 k, g j z * g (k - j) w := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Ioo] at hj
        rw [ih j hj.2 (by omega) z hz, ih (k - j) (by omega) (by omega) w hw]
      rw [hs, ← h0 z hz, ← h0 w hw]
      ring
    have hf0pow : ∀ z : ℂ, z ≠ 0 → ∀ N : ℕ, f 0 (z ^ N) = f 0 z ^ N := by
      intro z hz N
      induction N with
      | zero => simp [hf1]
      | succ N ihN => rw [pow_succ, hfm _ _ (pow_ne_zero _ hz) hz, ihN, pow_succ]
    have hdpow : ∀ z : ℂ, z ≠ 0 → ∀ N : ℕ,
        f k (z ^ (N + 1)) - g k (z ^ (N + 1)) = (N + 1) * f 0 z ^ N * (f k z - g k z) := by
      intro z hz N
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [pow_succ, hd_mul _ _ (pow_ne_zero _ hz) hz, ihN, hf0pow z hz]
        push_cast
        ring
    have hf0ne : ∀ z : ℂ, z ≠ 0 → f 0 z ≠ 0 := by
      intro z hz h
      have := hfm z z⁻¹ hz (inv_ne_zero hz)
      rw [mul_inv_cancel₀ hz, hf1, h, zero_mul] at this
      exact one_ne_zero this
    have hroot : ∀ (ζ : ℂ) (N : ℕ), ζ ^ (N + 1) = 1 → f k ζ - g k ζ = 0 := by
      intro ζ N hpow
      have hζ : ζ ≠ 0 := by
        rintro rfl
        simp at hpow
      have h1 := hdpow ζ hζ N
      rw [hpow, hfk1 k hkpos hk, hgk1 k hkpos hk, sub_zero] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 (Nat.cast_add_one_ne_zero N)
        · exact absurd h3 (pow_ne_zero _ (hf0ne ζ hζ))
      · exact h2
    have hdan : AnalyticOnNhd ℂ (fun z => f k z - g k z) ({0}ᶜ : Set ℂ) :=
      (hfa k hk).sub (hga k hk)
    have hpc : IsPreconnected ({0}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
    have h1mem : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) := by simp
    have hzero := hdan.eqOn_zero_of_preconnected_of_frequently_eq_zero hpc h1mem
      (Fab3.freq_roots (fun z => f k z - g k z) hroot)
    have hz' : z ∈ ({0}ᶜ : Set ℂ) := by simpa using hz
    have := hzero hz'
    simp only [Pi.zero_apply] at this
    exact sub_eq_zero.mp this
