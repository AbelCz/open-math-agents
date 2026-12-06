import OMAStatements.S_mo_41520

-- Problem: For Ising models on finite graphs, is the gradient of $Z$ (w.r.t. coupling and external field) easier to compute than $Z$?
-- Upstream: formal-conjectures statements/mo-41520.lean:0 (declaration OMA.S_mo_41520.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_41520 in
theorem part_disj_41520 {V W : Type} [Fintype V] [Fintype W] (E : Finset (V × V)) (F : Finset (W × W))
    (J h : ℝ) : partition (disjoint E F) J h = partition E J h * partition F J h := by
  classical
  have hE : ∀ s : V ⊕ W → Bool, energy (disjoint E F) s =
      energy E (s ∘ Sum.inl) + energy F (s ∘ Sum.inr) := by
    intro s
    unfold energy disjoint
    rw [Finset.sum_union, Finset.sum_map, Finset.sum_map]
    · simp
    · rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_map, Function.Embedding.coe_prodMap] at ha hb
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, _, hy⟩ := hb
      simp [Prod.ext_iff] at hy
  have hM : ∀ s : V ⊕ W → Bool, magnetization s =
      magnetization (s ∘ Sum.inl) + magnetization (s ∘ Sum.inr) := by
    intro s
    unfold magnetization
    rw [Fintype.sum_sum_type]
    simp
  unfold partition
  simp only [hE, hM]
  have H1 := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W Bool)
    (fun x : V ⊕ W → Bool => Real.exp (J * (energy E (x ∘ Sum.inl) + energy F (x ∘ Sum.inr)) +
        h * (magnetization (x ∘ Sum.inl) + magnetization (x ∘ Sum.inr))))
    (fun p : (V → Bool) × (W → Bool) => Real.exp (J * (energy E p.1 + energy F p.2) +
      h * (magnetization p.1 + magnetization p.2))) (fun x => by simp [Equiv.sumArrowEquivProdArrow])
  have H2 : (∑ p : (V → Bool) × (W → Bool), Real.exp (J * (energy E p.1 + energy F p.2) +
      h * (magnetization p.1 + magnetization p.2))) =
      (∑ s : V → Bool, Real.exp (J * energy E s + h * magnetization s)) *
      ∑ s : W → Bool, Real.exp (J * energy F s + h * magnetization s) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← H2]
  convert H1 using 1
  congr!

open OMA.S_mo_41520 in
theorem part_empty_41520 (J h : ℝ) :
    partition (∅ : Finset (Unit × Unit)) J h = Real.exp h + Real.exp (-h) := by
  classical
  have H := Fintype.sum_equiv (Equiv.funUnique Unit Bool)
    (fun s : Unit → Bool => Real.exp (J * energy (∅ : Finset (Unit × Unit)) s + h * magnetization s))
    (fun b : Bool => Real.exp (h * spin b)) (fun s => by simp [energy, magnetization, Equiv.funUnique])
  have H2 : (∑ b : Bool, Real.exp (h * spin b)) = Real.exp h + Real.exp (-h) := by
    rw [Fintype.sum_bool]
    simp [spin]
  unfold partition
  rw [← H2]
  convert H using 1
  congr!

open OMA.S_mo_41520 in
theorem part_edge_41520 (J : ℝ) :
    partition ({(false, true)} : Finset (Bool × Bool)) J 0 = 2 * Real.exp J + 2 * Real.exp (-J) := by
  classical
  have H := Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool)
    (fun s : Bool → Bool => Real.exp (J * energy ({(false, true)} : Finset (Bool × Bool)) s + 0 * magnetization s))
    (fun p : Bool × Bool => Real.exp (J * (spin p.1 * spin p.2))) (fun s => by simp [energy, Equiv.boolArrowEquivProd])
  have H2 : (∑ p : Bool × Bool, Real.exp (J * (spin p.1 * spin p.2))) = 2 * Real.exp J + 2 * Real.exp (-J) := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool, spin]
    ring
  unfold partition
  rw [← H2]
  convert H using 1
  congr!

open OMA.S_mo_41520 in
theorem OMA.solution : type_of% @OMA.S_mo_41520.main := by
  intro V _ E
  have hdiffh : ∀ J : ℝ, Differentiable ℝ (partition E J) := by
    intro J
    unfold partition
    fun_prop
  have hdiffJ : Differentiable ℝ (fun x => partition E x 0) := by
    unfold partition
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · intro J h hh
    have e1 : partition (isolated E) J = fun h => partition E J h * (Real.exp h + Real.exp (-h)) := by
      funext h
      unfold isolated
      rw [part_disj_41520, part_empty_41520]
    have hne : Real.exp h - Real.exp (-h) ≠ 0 := by
      intro h0
      have : Real.exp h = Real.exp (-h) := by linarith
      have := Real.exp_injective this
      apply hh; linarith
    rw [e1, deriv_fun_mul (hdiffh J h) (by fun_prop)]
    have : deriv (fun h : ℝ => Real.exp h + Real.exp (-h)) h = Real.exp h - Real.exp (-h) := by
      have hd : HasDerivAt (fun h : ℝ => Real.exp h + Real.exp (-h)) (Real.exp h - Real.exp (-h)) h := by
        have := (Real.hasDerivAt_exp h).add ((Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_neg h))
        exact this.congr_deriv (by ring)
      exact hd.deriv
    rw [this]
    field_simp
    ring
  · intro J hJ
    have e1 : (fun x => partition (oneEdge E) x 0) =
        fun x => partition E x 0 * (2 * Real.exp x + 2 * Real.exp (-x)) := by
      funext x
      unfold oneEdge
      rw [part_disj_41520, part_edge_41520]
    have hne : 2 * Real.exp J - 2 * Real.exp (-J) ≠ 0 := by
      intro h0
      have : Real.exp J = Real.exp (-J) := by linarith
      have := Real.exp_injective this
      apply hJ; linarith
    rw [e1, deriv_fun_mul (hdiffJ J) (by fun_prop)]
    have : deriv (fun x : ℝ => 2 * Real.exp x + 2 * Real.exp (-x)) J = 2 * Real.exp J - 2 * Real.exp (-J) := by
      have hd : HasDerivAt (fun x : ℝ => 2 * Real.exp x + 2 * Real.exp (-x))
          (2 * Real.exp J - 2 * Real.exp (-J)) J := by
        have := ((Real.hasDerivAt_exp J).const_mul 2).add (((Real.hasDerivAt_exp (-J)).comp J (hasDerivAt_neg J)).const_mul 2)
        exact this.congr_deriv (by ring)
      exact hd.deriv
    rw [this]
    have hne' : Real.exp J - Real.exp (-J) ≠ 0 := by
      intro h0; apply hne; linarith
    field_simp
    ring
  · classical
    unfold partition
    simp
