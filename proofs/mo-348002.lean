import OMAStatements.S_mo_348002

import Mathlib

open MvPowerSeries

lemma kill348002 {σ τ R : Type*} [Finite τ] [CommRing R] (e : σ ↪ τ)
    (f : τ → MvPowerSeries τ R) (h : MvPowerSeries τ R)
    (hf0 : ∀ i, constantCoeff (f i) = 0)
    (hz : ∀ t, t ∉ Set.range e → killCompl e (f t) = 0) :
    killCompl e (subst f h) = subst (fun i => killCompl e (f (e i))) (killCompl e h) := by
  classical
  have : Finite σ := Finite.of_injective e e.injective
  have hp : ∀ d : τ →₀ ℕ, killCompl e (d.prod fun s k => f s ^ k) =
      d.prod fun s k => (killCompl e (f s)) ^ k := by
    intro d; simp [Finsupp.prod, map_prod, map_pow]
  have hs : HasSubst f := hasSubst_of_constantCoeff_zero hf0
  have hs' : HasSubst (fun i => killCompl e (f (e i))) := by
    apply hasSubst_of_constantCoeff_zero
    intro i
    have h0 : constantCoeff (killCompl e (f (e i))) = constantCoeff (f (e i)) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
        coeff_zero_eq_constantCoeff_apply]
    rw [h0]; exact hf0 _
  ext n
  rw [coeff_killCompl, coeff_subst hs, coeff_subst hs']
  symm
  have key : ∀ d : τ →₀ ℕ, coeff d h • coeff (Finsupp.embDomain e n) (d.prod fun s k => f s ^ k) =
      if hd : d ∈ Set.range (Finsupp.embDomain e) then
        coeff d h • coeff (Finsupp.embDomain e n) (d.prod fun s k => f s ^ k) else 0 := by
    intro d
    split_ifs with hd
    · rfl
    · have : coeff (Finsupp.embDomain e n) (d.prod fun s k => f s ^ k) = 0 := by
        rw [← coeff_killCompl (e := e), hp]
        have hnot : ¬ (↑d.support ⊆ Set.range e) := by
          rwa [← Finsupp.mem_range_embDomain_iff]
        simp only [Set.not_subset] at hnot
        obtain ⟨j, hj, hjn⟩ := hnot
        have hj' : j ∈ d.support := hj
        have : (d.prod fun s k => (killCompl e (f s)) ^ k) = 0 := by
          unfold Finsupp.prod
          apply Finset.prod_eq_zero hj'
          show (killCompl e (f j)) ^ d j = 0
          rw [hz j hjn]
          exact zero_pow (Finsupp.mem_support_iff.mp hj')
        simp [this]
      simp [this]
  have hinj := Finsupp.embDomain_injective (M := ℕ) e
  have h1 : (∑ᶠ d : τ →₀ ℕ, coeff d h • coeff (Finsupp.embDomain e n) (d.prod fun s k => f s ^ k)) =
      ∑ᶠ d' : σ →₀ ℕ, coeff (Finsupp.embDomain e d') h •
        coeff (Finsupp.embDomain e n) ((Finsupp.embDomain e d').prod fun s k => f s ^ k) := by
    have h2 : (∑ᶠ d : τ →₀ ℕ, coeff d h • coeff (Finsupp.embDomain e n) (d.prod fun s k => f s ^ k)) =
        ∑ᶠ d ∈ Set.range (Finsupp.embDomain e : (σ →₀ ℕ) → τ →₀ ℕ),
          coeff d h • coeff (Finsupp.embDomain e n) (d.prod fun s k => f s ^ k) := by
      rw [finsum_mem_def]
      congr 1
      funext d
      by_cases hd : d ∈ Set.range (Finsupp.embDomain e : (σ →₀ ℕ) → τ →₀ ℕ)
      · simp [Set.indicator, hd]
      · rw [key d]; simp [Set.indicator, hd]
    rw [h2, finsum_mem_range hinj]
  rw [h1]
  apply finsum_congr
  intro d'
  rw [coeff_killCompl, Finsupp.prod_embDomain]
  have : coeff (Finsupp.embDomain e n) (d'.prod fun a b => f (e a) ^ b) =
      coeff n (d'.prod fun s k => killCompl e (f (e s)) ^ k) := by
    rw [← coeff_killCompl (e := e)]
    simp [Finsupp.prod, map_prod, map_pow]
  rw [this]

theorem OMA.solution : type_of% @OMA.S_mo_348002.main := by
  intro σ τ R _ _ e f g h n hf0 hfg reducedF reducedG
  have hz : ∀ t, t ∉ Set.range e → killCompl e (f t) = 0 := by
    intro t ht
    rw [hfg t, map_mul, killCompl_X_eq_zero ht, zero_mul]
  have K := kill348002 e f
  refine ⟨fun i => ?_, ?_⟩
  · show killCompl e (f (e i)) = X i * subst (fun i => killCompl e (f (e i))) (killCompl e (g (e i)))
    rw [← K (g (e i)) hf0 hz]
    conv_lhs => rw [hfg (e i)]
    rw [map_mul, killCompl_X]
  · rw [← coeff_killCompl, K h hf0 hz]
