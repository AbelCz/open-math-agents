import OMAStatements.S_arxiv_2602_06011

-- Problem: Excursion decomposition of the XOR-Ising model
-- Upstream: formal-conjectures statements/arxiv-2602.06011.lean:0 (declaration OMA.S_arxiv_2602_06011.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2602_06011 in
lemma OMA.signsum (n : ℕ) :
    ∑ b : Bool, sign b ^ n = if Even n then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [sign, if_true, Bool.false_eq_true, if_false, one_pow]
  split_ifs with h
  · rw [h.neg_one_pow]; norm_num
  · rw [Nat.not_even_iff_odd] at h
    rw [h.neg_one_pow]; norm_num

open OMA.S_arxiv_2602_06011 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  have key : ∀ s : C → Bool, ∏ v ∈ A, sign (s (cluster v)) =
      ∏ c, sign (s c) ^ (A.filter fun v => cluster v = c).card := by
    intro s
    rw [← Finset.prod_fiberwise' A cluster (fun c => sign (s c))]
    apply Finset.prod_congr rfl
    intro c _
    rw [Finset.prod_const]
  simp_rw [key]
  have h2 := Finset.sum_prod_piFinset (ι := C) (Finset.univ : Finset Bool)
    (fun c b => sign b ^ (A.filter fun v => cluster v = c).card)
  rw [Fintype.piFinset_univ] at h2
  rw [h2]
  simp_rw [OMA.signsum]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun c _ => if_pos (h c)), Finset.prod_const, Finset.card_univ]
  · rw [not_forall] at h
    obtain ⟨c, hc⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)
