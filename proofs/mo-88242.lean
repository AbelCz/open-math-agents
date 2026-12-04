import OMAStatements.S_mo_88242
import Mathlib

open Polynomial

namespace Fab3

theorem not_rat {p : ℕ} (hp : p.Prime) (hodd : Odd p) {t : ℝ} (ht : t ^ p = p) :
    Irrational t := by
  refine irrational_nrt_of_notint_nrt p (p : ℤ) (by exact_mod_cast ht) ?_ hp.pos
  rintro ⟨y, rfl⟩
  have hy : y ^ p = (p : ℤ) := by exact_mod_cast ht
  have h2p : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  rcases le_or_gt y 1 with h1 | h2
  · have : y ^ p ≤ 1 := by
      rcases le_or_gt y 0 with h0 | h0
      · have := hodd.pow_nonpos h0; linarith
      · have : y = 1 := by omega
        rw [this]; simp
    linarith
  · have h2' : (2 : ℤ) ≤ y := h2
    have : (2 : ℤ) ^ p ≤ y ^ p := pow_le_pow_left₀ (by norm_num) h2' p
    have h3 : (p : ℤ) < 2 ^ p := by exact_mod_cast Nat.lt_two_pow_self (n := p)
    linarith

theorem no_root {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ∃ x ∈ OMA.S_mo_88242.K p, x ^ p = (p : ℂ) := by
  rintro ⟨x, hxK, hxp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp0 : p ≠ 0 := hp.ne_zero
  set t : ℝ := (p : ℝ) ^ ((p : ℝ)⁻¹) with ht
  have htp : t ^ p = p := Real.rpow_inv_natCast_pow (Nat.cast_nonneg p) hp0
  have htpC : (t : ℂ) ^ p = p := by exact_mod_cast htp
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  have ht0 : (t : ℂ) ≠ 0 := by
    intro h; rw [h, zero_pow hp0] at htpC; exact hpC htpC.symm
  have htK : (t : ℂ) ∈ OMA.S_mo_88242.K p := by
    have hω : (x / t) ^ p = 1 := by rw [div_pow, hxp, htpC, div_self hpC]
    have hωK : x / t ∈ OMA.S_mo_88242.K p :=
      IntermediateField.subset_adjoin ℚ _ ⟨1, by simpa using hω⟩
    have hx0 : x ≠ 0 := by
      intro h; rw [h, zero_pow hp0] at hxp; exact hpC hxp.symm
    have : (t : ℂ) = x / (x / t) := by field_simp
    rw [this]; exact div_mem hxK hωK
  obtain ⟨T, hTS, htT⟩ := IntermediateField.exists_finset_of_mem_adjoin htK
  have h' : ∀ z ∈ T, ∃ k : ℕ, z ^ (p ^ k) = 1 := fun z hz => hTS hz
  choose! k hk using h'
  set N := T.sup k with hNdef
  have hNall : ∀ z ∈ T, z ^ (p ^ N) = 1 := by
    intro z hz
    obtain ⟨d, hd⟩ := pow_dvd_pow p (Finset.le_sup hz : k z ≤ N)
    rw [hd, pow_mul, hk z hz, one_pow]
  have hn0 : p ^ N ≠ 0 := pow_ne_zero _ hp0
  haveI : NeZero (p ^ N) := ⟨hn0⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ N : ℕ)) with hζd
  have hζ : IsPrimitiveRoot ζ (p ^ N) := Complex.isPrimitiveRoot_exp _ hn0
  set L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ} with hL
  have hTL : IntermediateField.adjoin ℚ (T : Set ℂ) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one (hNall z hz)
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i
  have htL : (t : ℂ) ∈ L := hTL htT
  have hζalg : IsAlgebraic ℚ ζ :=
    ((hζ.isIntegral (Nat.pos_of_ne_zero hn0)).tower_top).isAlgebraic
  haveI : IsCyclotomicExtension {p ^ N} ℚ L := by
    change IsCyclotomicExtension {p ^ N} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζalg]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  have hLab : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {p ^ N} ℚ L
  set E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {(t : ℂ)} with hE
  have hEL : E ≤ L := by
    rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact htL
  haveI : IsAbelianGalois ℚ E :=
    @IsAbelianGalois.of_algHom ℚ E L _ _ _ _ _ (IntermediateField.inclusion hEL) hLab
  have hreal : ∀ e ∈ E, ∃ s : ℝ, (s : ℂ) = e := by
    have : E ≤ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange := by
      rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact ⟨t, rfl⟩
    intro e he; obtain ⟨s, hs⟩ := this he; exact ⟨s, hs⟩
  set tE : E := ⟨(t : ℂ), IntermediateField.mem_adjoin_simple_self ℚ _⟩ with htE
  have hsplit := IsGalois.splits ℚ tE
  have hmin : minpoly ℚ (t : ℂ) = minpoly ℚ tE :=
    minpoly.algebraMap_eq (algebraMap E ℂ).injective tE
  set q := minpoly ℚ (t : ℂ) with hq
  have hint : IsIntegral ℚ (t : ℂ) := by
    refine ⟨X ^ p - C (p : ℚ), monic_X_pow_sub_C _ hp0, ?_⟩
    simp [htpC]
  have hq0 : q ≠ 0 := minpoly.ne_zero hint
  have hqdvd : q ∣ X ^ p - C (p : ℚ) := minpoly.dvd ℚ _ (by simp [htpC])
  have hrootsE : ∀ y : ℂ, aeval y q = 0 → y ∈ E := by
    intro y hy
    rw [← hmin] at hsplit
    have h1 := Polynomial.Splits.roots_map hsplit (algebraMap E ℂ)
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h1
    have hy' : y ∈ (q.map (algebraMap ℚ ℂ)).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hq0), IsRoot, eval_map, ← aeval_def]
      exact hy
    rw [h1, Multiset.mem_map] at hy'
    obtain ⟨e, _, rfl⟩ := hy'
    exact e.2
  have hdeg : 2 ≤ q.natDegree := by
    have h1 : q.natDegree ≠ 1 := by
      intro h
      rw [minpoly.natDegree_eq_one_iff] at h
      obtain ⟨r, hr⟩ := h
      have h2 : ((r : ℝ) : ℂ) = (t : ℂ) := by rw [← hr]; simp
      have h3 : (r : ℝ) = t := by exact_mod_cast h2
      exact (not_rat hp hodd htp) ⟨r, h3⟩
    have hpos : 0 < q.natDegree := minpoly.natDegree_pos hint
    omega
  have hsep : q.Separable := (minpoly.irreducible hint).separable
  have hcard : Fintype.card (q.rootSet ℂ) = q.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have htroot : (t : ℂ) ∈ q.rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne hq0]; exact minpoly.aeval ℚ _
  have hc1 : 1 < Fintype.card (q.rootSet ℂ) := by rw [hcard]; omega
  obtain ⟨⟨y, hy⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card hc1
    (⟨(t : ℂ), htroot⟩ : q.rootSet ℂ)
  have hyq : aeval y q = 0 := (Polynomial.mem_rootSet_of_ne hq0).mp hy
  obtain ⟨s, rfl⟩ := hreal y (hrootsE y hyq)
  have hsp : ((s : ℝ) : ℂ) ^ p = p := by
    obtain ⟨g, hg⟩ := hqdvd
    have h1 := congrArg (aeval ((s : ℝ) : ℂ)) hg
    simp [hyq] at h1
    linear_combination h1
  have hst : s = t := by
    have h1 : s ^ p = t ^ p := by rw [htp]; exact_mod_cast hsp
    exact hodd.strictMono_pow.injective h1
  exact hne (by subst hst; rfl)

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_88242.main := by
  refine ⟨fun p hp hp2 => Fab3.no_root hp hp2, ?_⟩
  set z : ℂ := Complex.exp (Real.pi * Complex.I / 4) with hz
  have h4 : z ^ 4 = -1 := by
    rw [hz, ← Complex.exp_nat_mul]
    have : ((4 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have hzK : z ∈ OMA.S_mo_88242.K 2 := IntermediateField.subset_adjoin ℚ _ ⟨3, by
    show z ^ (2 ^ 3) = 1
    have : z ^ (2 ^ 3) = (z ^ 4) ^ 2 := by ring
    rw [this, h4]; norm_num⟩
  refine ⟨z + z ^ 7, add_mem hzK (pow_mem hzK 7), ?_⟩
  linear_combination (z ^ 2 * (z ^ 8 - z ^ 4 + 1) + 2 * (z ^ 4 - 1)) * h4
