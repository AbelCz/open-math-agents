import OMAStatements.S_mo_419675

open OMA.S_mo_419675

def gpot (k a : Fin 3) : ℤ := if a = k + 2 then 1 else 0

lemma inc_pot : ∀ k a b : Fin 3, a ≠ k → b ≠ k → inc a b = gpot k b - gpot k a := by
  unfold inc gpot
  decide

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  intro D V F _ _ _ flip rot vertex face c outer hff hfne hv hf hc hout hother
  by_contra hcon
  push Not at hcon
  choose kf hkf using hcon
  -- total sum over all darts
  have htot1 : (∑ d, inc (c d) (c (rot (flip d)))) =
      ∑ f, ∑ d, if face d = f then inc (c d) (c (rot (flip d))) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    simp
  have htot2 : (∑ f, ∑ d, if face d = f then inc (c d) (c (rot (flip d))) else 0) ≠ 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ outer)]
    rw [Finset.sum_eq_zero (fun f hf' => hother f (Finset.ne_of_mem_erase hf'))]
    simpa using hout
  rw [← htot1] at htot2
  apply htot2
  -- reindex by flip
  have hre : (∑ d, inc (c d) (c (rot (flip d)))) = ∑ e, inc (c e) (c (rot e)) := by
    rw [← Equiv.sum_comp flip (fun d => inc (c d) (c (rot (flip d))))]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [hc, hff]
  rw [hre]
  let G : D → ℤ := fun d => gpot (kf (vertex d)) (c d)
  have hstep : ∀ e, inc (c e) (c (rot e)) = G (rot e) - G e := by
    intro e
    have h1 := hkf (vertex e) e rfl
    have h2 := hkf (vertex (rot e)) (rot e) rfl
    rw [hv e] at h2
    have := inc_pot (kf (vertex e)) (c e) (c (rot e)) (by simpa using h1) (by simpa using h2)
    simp only [G, hv e]
    exact this
  simp only [hstep, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp rot G]
  simp
