import OMAStatements.S_mo_457091

-- Problem: Tweak the numerators in the alternating harmonic series so that the partial sums alternate across $0$. What's the pattern in the numerators?
-- Upstream: formal-conjectures statements/mo-457091.lean:0 (declaration OMA.S_mo_457091.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_457091 in
def Lst : List ℕ := [1, 2, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2]

open OMA.S_mo_457091 in
theorem Lst_check : ∀ n ∈ Finset.Icc 2 200,
    (0 ≤ (-1 : ℚ) ^ (n - 1) * S (fun k => Lst.getD (k - 1) 0) n + (Lst.getD (n - 1) 0 : ℕ) / n) ∧
    (Lst.getD (n - 1) 0 = 1 ∨ (Lst.getD (n - 1) 0 = 2 ∧
      ¬ (0 ≤ (-1 : ℚ) ^ (n - 1) * S (fun k => Lst.getD (k - 1) 0) n + (1 : ℕ) / n))) := by
  decide +kernel

open OMA.S_mo_457091 in
theorem OMA.solution : type_of% @OMA.S_mo_457091.main := by
  intro u hu1 hu
  have key : ∀ n, 1 ≤ n → n ≤ 200 → u n = Lst.getD (n - 1) 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h1 h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · simpa [hu1] using (by decide : Lst.getD 0 0 = 1).symm
      · have hS : S u n = S (fun k => Lst.getD (k - 1) 0) n := by
          unfold S
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_Ico] at hk
          rw [ih k hk.2 hk.1 (by omega)]
        obtain ⟨c1, c2⟩ := Lst_check n (Finset.mem_Icc.2 ⟨by omega, h2⟩)
        have hn := hu n (by omega)
        obtain ⟨⟨hpos, hc⟩, hmin⟩ := hn
        unfold Cond at hc
        rw [hS] at hc
        rcases c2 with h | ⟨h, hnc⟩
        · have : 0 < u n := hpos
          have hle : u n ≤ 1 := by
            apply hmin
            refine ⟨by omega, ?_⟩
            unfold Cond; rw [hS]
            rw [h] at c1; exact_mod_cast c1
          omega
        · have hle : u n ≤ 2 := by
            apply hmin
            refine ⟨by omega, ?_⟩
            unfold Cond; rw [hS]; rw [h] at c1; exact_mod_cast c1
          have : u n ≠ 1 := by
            intro e; rw [e] at hc; exact hnc (by exact_mod_cast hc)
          omega
  refine ⟨[0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1], by decide, ?_⟩
  have hm : (List.range' 51 150).map u = (List.range' 51 150).map (fun n => Lst.getD (n - 1) 0) := by
    apply List.map_congr_left
    intro n hn
    rw [List.mem_range'_1] at hn
    exact key n (by omega) (by omega)
  rw [hm]
  decide +kernel
