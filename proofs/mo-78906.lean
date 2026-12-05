import OMAStatements.S_mo_78906

-- Problem: How many ways to partition $n=a.b$ into $a$ equal sized parts with equal sums?
-- Upstream: formal-conjectures statements/mo-78906.lean:0 (declaration OMA.S_mo_78906.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open OMA.S_mo_78906 MvPolynomial

open Classical in
lemma son44_prod {σ α : Type} (S : Finset α) (deg : α → (σ →₀ ℕ)) (d : σ →₀ ℕ) :
    (∏ B ∈ S, (1 + monomial (deg B) (1 : ℕ))).coeff d =
      (S.powerset.filter fun P => ∑ B ∈ P, deg B = d).card := by
  rw [Finset.prod_one_add, coeff_sum]
  have : ∀ t ∈ S.powerset, (∏ B ∈ t, monomial (deg B) (1 : ℕ)).coeff d =
      if ∑ B ∈ t, deg B = d then 1 else 0 := by
    intro t _
    have h : ∀ t : Finset α, ∏ B ∈ t, monomial (deg B) (1 : ℕ) = monomial (∑ B ∈ t, deg B) (1 : ℕ) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul, mul_one]
    rw [h t, coeff_monomial]
  rw [Finset.sum_congr rfl this, Finset.sum_boole]
  simp

lemma son44_none {n : ℕ} (P : Finset (Finset (Fin n))) :
    (∑ B ∈ P, blockDegree B) none = P.card := by
  rw [Finsupp.finsetSum_apply]
  simp [blockDegree, Finsupp.single_apply]

lemma son44_some {n : ℕ} (P : Finset (Finset (Fin n))) (i : Fin n) :
    (∑ B ∈ P, blockDegree B) (some i) = (P.filter (fun B => i ∈ B)).card := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [blockDegree, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp

lemma son44_tnone (a n : ℕ) : (targetDegree a n) none = a := by
  simp [targetDegree, Finsupp.single_apply, Finsupp.finsetSum_apply]

lemma son44_tsome (a n : ℕ) (i : Fin n) : (targetDegree a n) (some i) = 1 := by
  simp [targetDegree, Finsupp.single_apply, Finsupp.finsetSum_apply]

theorem OMA.solution : type_of% @OMA.S_mo_78906.main := by
  intro a b _ _
  classical
  unfold generatingPolynomial
  rw [son44_prod]
  congr 1
  unfold partitions
  ext P
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hP, h⟩
    refine ⟨hP, ?_, ?_⟩
    · have := congrArg (fun f => f none) h
      simpa [son44_none, son44_tnone] using this
    · intro i
      have := congrArg (fun f => f (some i)) h
      simpa [son44_some, son44_tsome] using this
  · rintro ⟨hP, hc, hi⟩
    refine ⟨hP, ?_⟩
    ext o
    cases o with
    | none => rw [son44_none, son44_tnone]; exact hc
    | some i => rw [son44_some, son44_tsome]; exact hi i
