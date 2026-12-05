import OMAStatements.S_mo_165165

-- Problem: Sum of Squares and Harmonic Functions
-- Upstream: formal-conjectures statements/mo-165165.lean:0 (declaration OMA.S_mo_165165.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

open MvPolynomial


lemma quad2 (p : MvPolynomial (Fin 2) ℝ) (hp : p.IsHomogeneous 2) :
    ∃ a b c : ℝ, p = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 := by
  refine ⟨coeff (Finsupp.single 0 2) p, coeff (Finsupp.single 0 1 + Finsupp.single 1 1) p,
    coeff (Finsupp.single 1 2) p, ?_⟩
  ext m
  have h1 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (Finsupp.single 0 2) 1 := by
    simp [X_pow_eq_monomial]
  have h2 : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X, monomial_mul]
  have h3 : (X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (Finsupp.single 1 2) 1 := by
    simp [X_pow_eq_monomial]
  rw [mul_assoc, h2, h1, h3]
  simp only [C_mul_monomial, coeff_add, coeff_monomial, mul_one]
  by_cases hc : coeff m p = 0
  · simp only [hc]
    split_ifs with e1 e2 e3 <;> simp_all
  · have hd := hp hc
    have hm : m 0 + m 1 = 2 := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd
    have e : m = Finsupp.single 0 2 ∨ m = Finsupp.single 0 1 + Finsupp.single 1 1 ∨ m = Finsupp.single 1 2 := by
      have : m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2 := by omega
      rcases this with h | h | h
      · right; right; ext i; fin_cases i <;> simp <;> omega
      · right; left; ext i; fin_cases i <;> simp <;> omega
      · left; ext i; fin_cases i <;> simp <;> omega
    rcases e with rfl | rfl | rfl
    · simp [Finsupp.ext_iff, Fin.forall_fin_two]
    · simp [Finsupp.ext_iff, Fin.forall_fin_two]
    · simp [Finsupp.ext_iff, Fin.forall_fin_two]


theorem OMA.solution : type_of% @OMA.S_mo_165165.main := by
  intro H
  obtain ⟨h, q, hh, hl, he, hs⟩ := H 2 1 (by norm_num) ![0, 1] (by intro i; fin_cases i <;> simp)
  obtain ⟨a, b, c, hq⟩ := quad2 (h 1) (by simpa using hh 1)
  have e0 : ∀ P : Fin 2 → ℝ, eval P (h 0) = 0 := by
    intro P
    by_cases hz : h 0 = 0
    · simp [hz]
    · have h0 : (h 0).IsHomogeneous 0 := by simpa using hh 0
      have := h0.totalDegree hz
      rw [totalDegree_eq_zero_iff_eq_C] at this
      have h3 := he 0
      rw [this] at h3 ⊢
      simpa using h3
  have h1 := he 1
  have h2 := hl 1
  rw [hq] at h1 h2
  simp [Fin.sum_univ_two] at h1 h2
  have h4 := congrArg (eval ![0, 1]) hs
  simp [Fin.sum_univ_two, e0] at h4
  have hp2 : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) ℝ) = 0 := by
    intro i
    have : (2 : MvPolynomial (Fin 2) ℝ) = C 2 := (map_ofNat C 2).symm
    rw [this]; exact pderiv_C
  simp only [hp2] at h2
  have h5 := congrArg (eval ![0, 1]) h2
  rw [hq] at h4
  simp at h5 h4
  have hnn : ∀ l : List (MvPolynomial (Fin 2) ℝ),
      0 ≤ eval ![0, 1] (l.map fun p => p ^ 2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih => simp only [List.map_cons, List.sum_cons, map_add, map_pow]; positivity
  have := hnn q
  subst h1
  linarith
