import OMAStatements.S_arxiv_2111_05162

open MvPolynomial

namespace Son70b

lemma deg_ne_zero_of {ι R : Type*} [CommRing R] (p : MvPolynomial ι R) {d : ι →₀ ℕ} (hd : d ∈ p.support) (i : ι)
    (h : d i ≠ 0) : p.degreeOf i ≠ 0 := by
  have := monomial_le_degreeOf i hd
  omega

lemma exists_of_deg_ne_zero {ι R : Type*} [CommRing R] (p : MvPolynomial ι R) (i : ι)
    (h : p.degreeOf i ≠ 0) : ∃ d ∈ p.support, d i ≠ 0 := by
  classical
  rw [degreeOf_eq_sup] at h
  have hne : p.support.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty] at hh
    simp [hh] at h
  obtain ⟨d, hd, hdd⟩ := Finset.exists_mem_eq_sup _ hne (fun m : ι →₀ ℕ => m i)
  exact ⟨d, hd, by rw [hdd] at h; exact h⟩

lemma cross {ι R : Type*} [CommRing R] [IsDomain R] (g h : MvPolynomial ι R)
    (hdis : ∀ k, g.degreeOf k = 0 ∨ h.degreeOf k = 0) (i j : ι)
    (hi : g.degreeOf i ≠ 0) (hj : h.degreeOf j ≠ 0) :
    ∃ d ∈ (g * h).support, d i ≠ 0 ∧ d j ≠ 0 := by
  classical
  obtain ⟨d1, hd1, hd1i⟩ := exists_of_deg_ne_zero g i hi
  obtain ⟨d2, hd2, hd2j⟩ := exists_of_deg_ne_zero h j hj
  refine ⟨d1 + d2, ?_, ?_, ?_⟩
  · rw [mem_support_iff, coeff_mul, Finset.sum_eq_single (d1, d2)]
    · exact mul_ne_zero (mem_support_iff.mp hd1) (mem_support_iff.mp hd2)
    · rintro ⟨a, b⟩ hab hne
      have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      simp only at hab
      by_contra hcon
      have ha : coeff a g ≠ 0 := left_ne_zero_of_mul hcon
      have hb : coeff b h ≠ 0 := right_ne_zero_of_mul hcon
      have haeq : a = d1 := by
        ext k
        have hk : a k + b k = d1 k + d2 k := by
          have := congrArg (fun m => m k) hab
          simpa using this
        rcases hdis k with h0 | h0
        · have h1 := monomial_le_degreeOf k (mem_support_iff.mpr ha)
          have h2 := monomial_le_degreeOf k hd1
          omega
        · have h1 := monomial_le_degreeOf k (mem_support_iff.mpr hb)
          have h2 := monomial_le_degreeOf k hd2
          omega
      have hbeq : b = d2 := by
        rw [haeq] at hab
        exact add_left_cancel hab
      exact hne (by rw [haeq, hbeq])
    · intro h0
      exfalso; apply h0
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  · simp only [Finsupp.add_apply]; omega
  · simp only [Finsupp.add_apply]; omega

lemma const_of {ι R : Type*} [CommRing R] (h : MvPolynomial ι R) (hz : ∀ i, h.degreeOf i = 0) :
    h = C (coeff 0 h) := by
  classical
  ext d
  rw [coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · have : coeff d h = 0 := by
      by_contra hne
      apply hd
      ext k
      have := monomial_le_degreeOf k (mem_support_iff.mpr hne)
      rw [hz k] at this
      simp; omega
    rw [this]; simp [Ne.symm hd]

lemma unit_of {ι R : Type*} [CommRing R] [IsDomain R] (f g h : MvPolynomial ι R) (hf : f = g * h)
    (prim : Ideal.span (Set.range fun d => f.coeff d) = ⊤)
    (hz : ∀ i, h.degreeOf i = 0) : IsUnit h := by
  have hc := const_of h hz
  set c := coeff 0 h
  have hdvd : ∀ d, c ∣ f.coeff d := by
    intro d
    rw [hf, hc, mul_comm, coeff_C_mul]
    exact Dvd.intro _ rfl
  have h1 : (1 : R) ∈ Ideal.span {c} := by
    have : Ideal.span (Set.range fun d => f.coeff d) ≤ Ideal.span {c} := by
      rw [Ideal.span_le]
      rintro _ ⟨d, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hdvd d)
    rw [prim] at this
    exact this Submodule.mem_top
  rw [Ideal.mem_span_singleton] at h1
  rw [hc]
  exact (isUnit_of_dvd_one h1).map C

end Son70b

open Son70b in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05162.main := by
  classical
  intro ι R _ _ _ f hle hocc hconn prim
  have hne : Nonempty ι := hconn.nonempty
  obtain ⟨i0⟩ := hne
  have hdeg1 : ∀ i, f.degreeOf i ≤ 1 := by
    intro i
    rw [degreeOf_eq_sup]
    exact Finset.sup_le (fun d hd => hle d hd i)
  have hdeg2 : ∀ i, f.degreeOf i ≠ 0 := by
    intro i
    obtain ⟨d, hd, hdi⟩ := hocc i
    exact deg_ne_zero_of f hd i hdi
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨u, hu1⟩ := hu.exists_right_inv
    have hf0 : f ≠ 0 := by
      intro h0
      exact hdeg2 i0 (by simp [h0])
    have hu0 : (u : MvPolynomial ι R) ≠ 0 := by
      rintro rfl; simp at hu1
    have := degreeOf_mul_eq (n := i0) hf0 hu0
    rw [hu1] at this
    simp at this
    exact hdeg2 i0 (by omega)
  · intro g h hgh
    have hf0 : f ≠ 0 := by
      intro h0
      exact hdeg2 i0 (by simp [h0])
    have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; exact hf0 hgh
    have hh0 : h ≠ 0 := by rintro rfl; simp at hgh; exact hf0 hgh
    have hsum : ∀ k, g.degreeOf k + h.degreeOf k = f.degreeOf k := by
      intro k; rw [hgh, degreeOf_mul_eq hg0 hh0]
    have hdis : ∀ k, g.degreeOf k = 0 ∨ h.degreeOf k = 0 := by
      intro k; have := hsum k; have := hdeg1 k; omega
    have hocc' : ∀ k, g.degreeOf k ≠ 0 ∨ h.degreeOf k ≠ 0 := by
      intro k; have := hsum k; have := hdeg2 k; omega
    have hnoadj : ∀ u v, g.degreeOf u ≠ 0 → h.degreeOf v ≠ 0 → ¬ (OMA.S_arxiv_2111_05162.missingPairs f).Adj u v := by
      intro u v hu hv hadj
      obtain ⟨d, hd, hdu, hdv⟩ := cross g h hdis u v hu hv
      rw [← hgh] at hd
      rcases hadj.2 d hd with h1 | h1
      · exact hdu h1
      · exact hdv h1
    have closed_g : ∀ u v, (OMA.S_arxiv_2111_05162.missingPairs f).Adj u v → g.degreeOf u ≠ 0 → g.degreeOf v ≠ 0 := by
      intro u v hadj hu
      rcases hocc' v with h1 | h1
      · exact h1
      · exact absurd hadj (hnoadj u v hu h1)
    have closed_h : ∀ u v, (OMA.S_arxiv_2111_05162.missingPairs f).Adj u v → h.degreeOf u ≠ 0 → h.degreeOf v ≠ 0 := by
      intro u v hadj hu
      rcases hocc' v with h1 | h1
      · exact absurd hadj.symm (hnoadj v u h1 hu)
      · exact h1
    by_cases hg : ∃ i, g.degreeOf i ≠ 0
    · obtain ⟨i, hi⟩ := hg
      have hall : ∀ v, g.degreeOf v ≠ 0 := by
        intro v
        have hr := hconn.preconnected i v
        rw [SimpleGraph.reachable_iff_reflTransGen] at hr
        induction hr with
        | refl => exact hi
        | tail _ hadj ih => exact closed_g _ _ hadj ih
      right
      exact unit_of f g h hgh prim (fun k => (hdis k).resolve_left (hall k))
    · push Not at hg
      left
      have := unit_of f h g (by rw [hgh, mul_comm]) prim hg
      exact this
