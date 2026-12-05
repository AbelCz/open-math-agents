import OMAStatements.S_mo_45135

-- Problem: elementary Abel function of a polynomial
-- Upstream: formal-conjectures statements/mo-45135.lean:0 (declaration OMA.S_mo_45135.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

open Polynomial Filter

lemma add_linear_tendsto (P : ℝ[X]) (c : ℝ) (hP : 2 ≤ P.natDegree) :
    (Tendsto (fun x => P.eval x) atTop atTop →
      Tendsto (fun x => (P + C c * X).eval x) atTop atTop) ∧
    (Tendsto (fun x => P.eval x) atTop atBot →
      Tendsto (fun x => (P + C c * X).eval x) atTop atBot) := by
  have hdeg : (C c * X : ℝ[X]).degree < P.degree := by
    refine lt_of_le_of_lt (degree_C_mul_X_le c) ?_
    rw [degree_eq_natDegree (by rintro rfl; simp at hP)]
    exact_mod_cast (by omega : 1 < P.natDegree)
  have hd : (P + C c * X).degree = P.degree := degree_add_eq_left_of_degree_lt hdeg
  have hl : (P + C c * X).leadingCoeff = P.leadingCoeff :=
    leadingCoeff_add_of_degree_lt' hdeg
  constructor
  · intro h
    rw [tendsto_atTop_iff_leadingCoeff_nonneg] at h ⊢
    rwa [hd, hl]
  · intro h
    rw [tendsto_atBot_iff_leadingCoeff_nonpos] at h ⊢
    rwa [hd, hl]

theorem OMA.solution : type_of% @OMA.S_mo_45135.main := by
  rintro ⟨F, p, hdeg, hp, hfix⟩
  have hfun : (fun x : ℝ => p.eval x) = F ∘ (fun y => 1 + y) ∘ F.symm := funext hp
  have hbij : Function.Bijective (fun x : ℝ => p.eval x) := by
    rw [hfun]
    exact F.bijective.comp ((Equiv.addLeft (1 : ℝ)).bijective.comp F.symm.bijective)
  have hcont : Continuous (fun x : ℝ => p.eval x) := p.continuous
  have hpd : 2 ≤ p.natDegree := hdeg
  have hfix' : ∀ x : ℝ, p.eval x ≠ x := hfix
  -- no fixed point means constant sign of p x - x
  have hsign : (∀ x, x < p.eval x) ∨ (∀ x, p.eval x < x) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcon
    have hg : Continuous (fun x : ℝ => p.eval x - x) := hcont.sub continuous_id
    have h0 : (0 : ℝ) ∈ (fun x : ℝ => p.eval x - x) '' Set.uIcc a b := by
      have := intermediate_value_uIcc (a := a) (b := b) hg.continuousOn
      apply this
      exact Set.mem_uIcc.2 (Or.inl ⟨by show p.eval a - a ≤ 0; linarith, by show 0 ≤ p.eval b - b; linarith⟩)
    obtain ⟨x, _, hx⟩ := h0
    exact hfix' x (by simpa [sub_eq_zero] using hx)
  rcases hcont.strictMono_of_inj hbij.1 with hmono | hanti
  · rcases hsign with hgt | hlt
    · have hlim : Tendsto (fun x : ℝ => (p.comp (-X)).eval x) atTop atBot := by
        simp only [eval_comp, eval_neg, eval_X]
        rw [tendsto_atTop_atBot]
        intro b
        obtain ⟨w, hw⟩ := hbij.2 b
        refine ⟨-w, fun a ha => ?_⟩
        have : p.eval (-a) ≤ p.eval w := hmono.monotone (by linarith)
        simpa [hw] using this
      have hr2 : 2 ≤ (p.comp (-X)).natDegree := by
        rw [natDegree_comp]; simp; omega
      have h2 := (add_linear_tendsto _ 1 hr2).2 hlim
      obtain ⟨x, hx⟩ := (h2.eventually (eventually_lt_atBot 0)).exists
      simp only [eval_add, eval_comp, eval_neg, eval_X, eval_mul, eval_C] at hx
      have := hgt (-x)
      linarith
    · have hlim : Tendsto (fun x : ℝ => p.eval x) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨w, hw⟩ := hbij.2 b
        refine ⟨w, fun a ha => ?_⟩
        have : p.eval w ≤ p.eval a := hmono.monotone ha
        simpa [hw] using this
      have h2 := (add_linear_tendsto p (-1) hpd).1 hlim
      obtain ⟨x, hx⟩ := (h2.eventually (eventually_gt_atTop 0)).exists
      simp only [eval_add, eval_mul, eval_C, eval_X] at hx
      have := hlt x
      linarith
  · rcases hsign with hgt | hlt
    · have h0 := hgt 0
      have h1 := hgt (p.eval 0)
      have h2 : p.eval (p.eval 0) < p.eval 0 := hanti h0
      linarith
    · have h0 := hlt 0
      have h1 := hlt (p.eval 0)
      have h2 : p.eval 0 < p.eval (p.eval 0) := hanti h0
      linarith
