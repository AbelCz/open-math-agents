import OMAStatements.S_mo_503992
import Mathlib

open MvPolynomial OMA.S_mo_503992

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503992.main) := by
  intro h
  have hf : atInfinity 1 (X 0 : Bivariate)
      = Polynomial.C (HahnSeries.single (-((1 : ℕ) : ℤ)) (1 : ℂ))
        * ∏ i : Fin 0, (Polynomial.X - Polynomial.C ((fun _ => 0 : Fin 0 → Series) i)) := by
    simp [atInfinity]
  obtain ⟨p, q, hpq, hle⟩ := h 1 0 (X 0) (HahnSeries.single (-((1 : ℕ) : ℤ)) (1 : ℂ))
    (fun _ => 0) one_pos (HahnSeries.single_ne_zero one_ne_zero) hf
    (fun i => i.elim0) (fun i => i.elim0)
  have hX : weightedTotalDegree' (![0, 1] : Fin 2 → ℕ) (X 0 : Bivariate) ≤ 0 := by
    unfold weightedTotalDegree'
    rw [Finset.sup_le_iff]
    intro s hs
    have hs' : s = Finsupp.single 0 1 := by
      have := support_X (R := ℂ) (n := (0 : Fin 2)) ▸ hs
      simpa using this
    subst hs'
    simp [Finsupp.weight_single]
  have hq : q = 0 := by
    by_contra hq0
    have hne : weightedTotalDegree' (![0, 1] : Fin 2 → ℕ) q ≠ ⊥ := by
      rwa [Ne, weightedTotalDegree'_eq_bot_iff]
    obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hne
    have h2 := hle.trans hX
    rw [← hk] at h2
    have h4 : max (2 * 1) (2 * 0) = 2 := by norm_num
    rw [h4] at h2
    have h5 : WithBot.some (k + 2) ≤ WithBot.some 0 := h2
    have h6 : k + 2 ≤ 0 := WithBot.coe_le_coe.mp h5
    omega
  rw [hq, add_zero] at hpq
  have h5 := congrArg (MvPolynomial.aeval (fun _ : Fin 2 => (Polynomial.X : Polynomial ℂ))) hpq
  rw [aeval_X, map_pow] at h5
  have h6 := congrArg Polynomial.natDegree h5
  rw [Polynomial.natDegree_X, Polynomial.natDegree_pow] at h6
  omega
