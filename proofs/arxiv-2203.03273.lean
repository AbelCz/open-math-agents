import OMAStatements.S_arxiv_2203_03273
import Mathlib

open OMA.S_arxiv_2203_03273 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := by
  intro G X _ _ _
  have hEF : ∀ g : G, g ∈ E G X ∨ g ∈ F G X := by
    intro g
    by_cases h : ∃ x : X, g • x = x
    · exact Or.inr h
    · left
      intro x hx
      exact h ⟨x, hx⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    obtain ⟨hE, hF⟩ := hcon
    obtain ⟨a, ha⟩ : ∃ a : G, a ∉ Subgroup.closure (E G X) := by
      by_contra h
      push_neg at h
      exact hE (Subgroup.eq_top_iff' _ |>.2 h)
    obtain ⟨b, hb⟩ : ∃ b : G, b ∉ Subgroup.closure (F G X) := by
      by_contra h
      push_neg at h
      exact hF (Subgroup.eq_top_iff' _ |>.2 h)
    have haF : a ∈ Subgroup.closure (F G X) := by
      rcases hEF a with h | h
      · exact absurd (Subgroup.subset_closure h) ha
      · exact Subgroup.subset_closure h
    have hbE : b ∈ Subgroup.closure (E G X) := by
      rcases hEF b with h | h
      · exact Subgroup.subset_closure h
      · exact absurd (Subgroup.subset_closure h) hb
    rcases hEF (a * b) with h | h
    · apply ha
      have h1 := Subgroup.mul_mem _ (Subgroup.subset_closure h) (Subgroup.inv_mem _ hbE)
      simpa using h1
    · apply hb
      have h1 := Subgroup.mul_mem _ (Subgroup.inv_mem _ haF) (Subgroup.subset_closure h)
      simpa using h1
  · rintro g x ⟨f, hf, hgx⟩
    have h1 : (f⁻¹ * g) • x = x := by
      rw [mul_smul, hgx, inv_smul_smul]
    have h2 : f⁻¹ * g ∈ Subgroup.closure (F G X) := Subgroup.subset_closure ⟨x, h1⟩
    have h3 := Subgroup.mul_mem _ hf h2
    simpa using h3
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g ⟨x, hx⟩
      have Q : ∀ n : ℕ, ∀ g : G, orderOf g = n → g • x = x →
          g ∈ Subgroup.closure {g | g ∈ F G X ∧ IsPrimePow (orderOf g)} := by
        intro n
        induction n using Nat.recOnPrimeCoprime with
        | zero =>
          intro g hg _
          exact absurd hg (orderOf_pos g).ne'
        | prime_pow p k hp =>
          intro g hg hgx
          by_cases hk : k = 0
          · subst hk
            rw [pow_zero, orderOf_eq_one_iff] at hg
            rw [hg]
            exact Subgroup.one_mem _
          · apply Subgroup.subset_closure
            refine ⟨⟨x, hgx⟩, ?_⟩
            rw [hg]
            exact ⟨p, k, hp.prime, Nat.pos_of_ne_zero hk, rfl⟩
        | coprime a b ha hb hab iha ihb =>
          intro g hg hgx
          have hstab : g ∈ MulAction.stabilizer G x := MulAction.mem_stabilizer_iff.2 hgx
          have h1 : orderOf (g ^ a) = b := by
            rw [orderOf_pow' g (by omega), hg, Nat.gcd_eq_right (Dvd.intro b rfl),
              Nat.mul_div_cancel_left b (by omega)]
          have h2 : orderOf (g ^ b) = a := by
            rw [orderOf_pow' g (by omega), hg, Nat.gcd_eq_right (Dvd.intro_left a rfl),
              Nat.mul_div_cancel a (by omega)]
          have m1 := ihb (g ^ a) h1
            (MulAction.mem_stabilizer_iff.1 (Subgroup.pow_mem _ hstab a))
          have m2 := iha (g ^ b) h2
            (MulAction.mem_stabilizer_iff.1 (Subgroup.pow_mem _ hstab b))
          have bez := Nat.gcd_eq_gcd_ab a b
          rw [hab.gcd_eq_one] at bez
          have hg1 : g = (g ^ a) ^ (Nat.gcdA a b) * (g ^ b) ^ (Nat.gcdB a b) := by
            rw [← zpow_natCast g a, ← zpow_natCast g b, ← zpow_mul, ← zpow_mul, ← zpow_add, ← bez]
            simp
          rw [hg1]
          exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ m1 _) (Subgroup.zpow_mem _ m2 _)
      exact Q _ g rfl hx
    · apply Subgroup.closure_mono
      intro g hg
      exact hg.1
