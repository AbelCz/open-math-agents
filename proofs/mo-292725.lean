import OMAStatements.S_mo_292725

open Polynomial

lemma rev_rev {R : Type*} [CommRing R] [IsDomain R] (p : R[X]) (h : p.coeff 0 ≠ 0) :
    p.reverse.reverse = p := by
  have h1 : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr h)
  have h2 : p.reverse.natDegree = p.natDegree := by rw [reverse_natDegree, h1]; simp
  show reflect p.reverse.natDegree p.reverse = p
  rw [h2]
  exact reflect_reflect

lemma unit_of_rev {R : Type*} [CommRing R] [IsDomain R] (a : R[X]) (h : a.coeff 0 ≠ 0)
    (hu : IsUnit a.reverse) : IsUnit a := by
  have h1 : a.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr h)
  have h3 : a.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  rw [reverse_natDegree, h1] at h3
  have h4 : a.natDegree = 0 := by simpa using h3
  rw [eq_C_of_natDegree_eq_zero h4] at hu ⊢
  rw [reverse_C] at hu
  exact isUnit_C.mpr (isUnit_C.mp hu)

lemma irr_rev {R : Type*} [CommRing R] [IsDomain R] (p : R[X]) (h : p.coeff 0 ≠ 0)
    (hp : Irreducible p) : Irreducible p.reverse := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hl : p.reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hp0
  have hrr := rev_rev p h
  refine ⟨fun hu => hp.not_isUnit (unit_of_rev p h hu), fun a b hab => ?_⟩
  have hc : a.coeff 0 * b.coeff 0 ≠ 0 := by
    have := congrArg (fun q => q.coeff 0) hab
    simp only [mul_coeff_zero] at this
    rw [← this]; exact hl
  have ha : a.coeff 0 ≠ 0 := left_ne_zero_of_mul hc
  have hb : b.coeff 0 ≠ 0 := right_ne_zero_of_mul hc
  have := congrArg reverse hab
  rw [reverse_mul_of_domain, hrr] at this
  rcases hp.isUnit_or_isUnit this with h1 | h1
  · exact Or.inl (unit_of_rev a ha h1)
  · exact Or.inr (unit_of_rev b hb h1)


lemma rev_map {R K : Type*} [CommRing R] [CommRing K] [IsDomain R] [IsDomain K] (φ : R →+* K)
    (hφ : Function.Injective φ) (p : R[X]) : (p.map φ).reverse = p.reverse.map φ := by
  unfold reverse
  rw [natDegree_map_eq_of_injective hφ]
  exact reflect_map φ p p.natDegree

lemma shift_irr {R : Type*} [CommRing R] (t : R) (p : R[X]) :
    Irreducible p ↔ Irreducible (aeval (X + C t) p) := by
  exact (MulEquiv.irreducible_iff (algEquivAevalXAddC t).toMulEquiv).symm

lemma main_aux (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] (g : R[X]) (hg : Irreducible g)
    (hu : IsUnit (g.coeff 0)) : Irreducible (g.map (algebraMap R K)) := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have h0 : g.coeff 0 ≠ 0 := hu.ne_zero
  have hh := irr_rev g h0 hg
  obtain ⟨u, hu'⟩ := hu
  have hlc : g.reverse.leadingCoeff = g.coeff 0 := by
    rw [reverse_leadingCoeff, trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr h0)]
  have hmon : (g.reverse * C (↑u⁻¹ : R)).Monic := by
    unfold Monic
    rw [leadingCoeff_mul, hlc, leadingCoeff_C, ← hu']
    simp
  have hirr : Irreducible (g.reverse * C (↑u⁻¹ : R)) :=
    (irreducible_mul_isUnit (isUnit_C.mpr u⁻¹.isUnit)).mpr hh
  have h1 := (hmon.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hirr
  rw [Polynomial.map_mul, map_C] at h1
  have h2 : Irreducible (g.reverse.map (algebraMap R K)) :=
    (irreducible_mul_isUnit (isUnit_C.mpr
      (u⁻¹.isUnit.map (algebraMap R K)))).mp h1
  have hc : (g.reverse.map (algebraMap R K)).coeff 0 ≠ 0 := by
    rw [coeff_map, coeff_zero_reverse]
    exact (map_ne_zero_iff _ hinj).mpr (leadingCoeff_ne_zero.mpr hg.ne_zero)
  have h3 := irr_rev _ hc h2
  rw [rev_map _ hinj g.reverse, rev_rev _ h0] at h3
  exact h3

lemma aeval_comp' {R : Type*} [CommRing R] (t : R) (p : R[X]) :
    aeval (X + C t) p = p.comp (X + C t) := by
  rw [aeval_def, comp]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_292725.main := by
  intro R K _ _ _ _ _ _ f a hf hu
  have hg := (shift_irr a f).mp hf
  have hco : (aeval (X + C a) f).coeff 0 = f.eval a := by
    rw [coeff_zero_eq_eval_zero, aeval_comp', eval_comp]
    simp
  have h := main_aux R K _ hg (by rw [hco]; exact hu)
  have e : (aeval (X + C a) f).map (algebraMap R K) =
      aeval (X + C (algebraMap R K a)) (f.map (algebraMap R K)) := by
    rw [aeval_comp', aeval_comp', Polynomial.map_comp]
    simp
  rw [e] at h
  exact (shift_irr _ _).mpr h
