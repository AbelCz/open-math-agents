import OMAStatements.S_arxiv_2202_08565

-- Problem: Complete intersections on Veronese surfaces
-- Upstream: formal-conjectures statements/arxiv-2202.08565.lean:0 (declaration OMA.S_arxiv_2202_08565.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565.main := by
  intro K _ _ _ n d _ hd t
  have hex : ∀ (s : ℕ) (m : Fin (n + 1) →₀ ℕ), s ≤ m.degree → ∃ a ≤ m, a.degree = s := by
    intro s
    induction s with
    | zero => intro m _; exact ⟨0, zero_le, by simp⟩
    | succ s ih =>
      intro m hm
      obtain ⟨a, ham, hadeg⟩ := ih m (by omega)
      have hne : a ≠ m := by
        rintro rfl
        omega
      have : ∃ i, a i < m i := by
        by_contra hcon
        push Not at hcon
        apply hne
        ext i
        exact le_antisymm (ham i) (hcon i)
      obtain ⟨i, hi⟩ := this
      refine ⟨a + Finsupp.single i 1, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [Finsupp.single_apply, Ne.symm hj, ham j]
      · rw [map_add, hadeg, Finsupp.degree_single]
  have hmon : ∀ (t : ℕ) (m : Fin (n + 1) →₀ ℕ), m.degree = t * d →
      ∃ q ∈ MvPolynomial.homogeneousSubmodule (OMA.S_arxiv_2202_08565.VeroneseVariables n d) K t,
        OMA.S_arxiv_2202_08565.substitution K n d q = MvPolynomial.monomial m 1 := by
    intro t
    induction t with
    | zero =>
      intro m hm
      have : m = 0 := (Finsupp.degree_eq_zero_iff m).1 (by simpa using hm)
      subst this
      exact ⟨1, MvPolynomial.isHomogeneous_one _ _, by simp⟩
    | succ t ih =>
      intro m hm
      obtain ⟨a, ham, hadeg⟩ := hex d m (by rw [hm]; nlinarith)
      have hsub : (m - a).degree = t * d := by
        have h1 : (m - a + a).degree = (m - a).degree + a.degree := by rw [map_add]
        rw [tsub_add_cancel_of_le ham, hm, hadeg] at h1
        nlinarith
      obtain ⟨q, hq, hqm⟩ := ih (m - a) hsub
      refine ⟨MvPolynomial.X ⟨a, hadeg⟩ * q, ?_, ?_⟩
      · have := (MvPolynomial.isHomogeneous_X K (⟨a, hadeg⟩ : OMA.S_arxiv_2202_08565.VeroneseVariables n d)).mul hq
        simpa [add_comm] using this
      · rw [map_mul, hqm]
        simp only [OMA.S_arxiv_2202_08565.substitution, MvPolynomial.aeval_X, MvPolynomial.monomial_mul, one_mul]
        rw [add_tsub_cancel_of_le ham]
  ext p
  simp only [Submodule.mem_map, AlgHom.toLinearMap_apply, MvPolynomial.mem_homogeneousSubmodule]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have := hq.aeval (fun a : OMA.S_arxiv_2202_08565.VeroneseVariables n d => (MvPolynomial.monomial a.val (1 : K)))
      (n := d) (fun a => MvPolynomial.isHomogeneous_monomial 1 a.2)
    simpa [mul_comm, OMA.S_arxiv_2202_08565.substitution] using this
  · intro hp
    rw [p.as_sum]
    have hmem : ∀ m ∈ p.support, ∃ q, q.IsHomogeneous t ∧
        OMA.S_arxiv_2202_08565.substitution K n d q = MvPolynomial.monomial m (p.coeff m) := by
      intro m hm
      have hdeg : m.degree = t * d := by
        have := hp (MvPolynomial.mem_support_iff.1 hm)
        rw [Finsupp.degree_eq_weight_one]; exact this
      obtain ⟨q, hq, hqm⟩ := hmon t m hdeg
      refine ⟨MvPolynomial.C (p.coeff m) * q, ?_, ?_⟩
      · have := (MvPolynomial.isHomogeneous_C (OMA.S_arxiv_2202_08565.VeroneseVariables n d) (p.coeff m)).mul hq
        rwa [zero_add] at this
      rw [map_mul, hqm, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    choose! Q hQ1 hQ2 using hmem
    refine ⟨∑ m ∈ p.support, Q m, ?_, ?_⟩
    · exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun m hm => hQ1 m hm)
    · rw [map_sum]
      exact Finset.sum_congr rfl (fun m hm => hQ2 m hm)


