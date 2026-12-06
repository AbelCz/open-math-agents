import OMAStatements.S_arxiv_2310_20245

-- Problem: Finding a Maximum Restricted $t$-Matching via Boolean Edge-CSP
-- Upstream: formal-conjectures statements/arxiv-2310.20245.lean:0 (declaration OMA.S_arxiv_2310_20245.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2310_20245 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main := by
  intro V D K E _ _ t b inside residual incident supported bounded
  classical
  have hdeg0 : ∀ k v (F : Finset (E k)), inside k v = false →
      degree (incident k) F v = 0 := by
    intro k v F hv
    unfold OMA.S_arxiv_2310_20245.degree
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ h
    have := supported k e v h
    rw [hv] at this
    exact absurd this (by simp)
  constructor
  · rintro ⟨d, star, hsum, hF⟩
    choose F hFne hFle hFeq using hF
    refine ⟨d, F, hFne, fun v => ?_⟩
    rw [← hsum v]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => hFeq k v)
  · rintro ⟨d, F, hFne, hsum⟩
    have hle : ∀ k v, degree (incident k) (F k) v ≤ b v := by
      intro k v
      have := hsum v
      have h2 : degree (incident k) (F k) v ≤ ∑ k', degree (incident k') (F k') v :=
        Finset.single_le_sum (f := fun k' => degree (incident k') (F k') v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    have hex : ∀ (k : K) (v : V), ∃ s : Finset (Fin t), s.card = degree (incident k) (F k) v := by
      intro k v
      have : degree (incident k) (F k) v ≤ (Finset.univ : Finset (Fin t)).card := by
        simpa using (hle k v).trans (bounded v)
      obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq this
      exact ⟨s, hs⟩
    choose S hS using hex
    have hstar : ∀ k (v : V),
        OMA.S_arxiv_2310_20245.starDegree (t := t) (inside k)
          (fun x : {v : V // inside k v = true} => S k x.1) v = degree (incident k) (F k) v := by
      intro k v
      unfold OMA.S_arxiv_2310_20245.starDegree
      by_cases h : inside k v = true
      · rw [dif_pos h]; exact hS k v
      · rw [dif_neg h]
        have : inside k v = false := by simpa using h
        rw [hdeg0 k v (F k) this]
    refine ⟨d, fun k x => S k x.1, fun v => ?_, fun k => ⟨F k, hFne k, hle k, fun v => (hstar k v).symm⟩⟩
    rw [← hsum v]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => hstar k v)


