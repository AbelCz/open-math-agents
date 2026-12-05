import OMAStatements.S_mo_72411

-- Problem: Bound on how many 2-colored graphs have maxredclique $i$, maxblueclique $j$
-- Upstream: formal-conjectures statements/mo-72411.lean:0 (declaration OMA.S_mo_72411.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem son44_ramsey {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ n a b : ℕ, a + b = n → ∀ s : Finset V,
      (∀ t ⊆ s, ¬ G.IsNClique (a + 1) t) → (∀ t ⊆ s, ¬ Gᶜ.IsNClique (b + 1) t) →
      s.card < (a + b).choose a := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab s hG hGc
    rcases Nat.eq_zero_or_pos s.card with h0 | hpos
    · rw [h0]; exact Nat.choose_pos (by omega)
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hpos
    rcases a with _ | a'
    · exfalso
      refine hG {v} (by simpa using hv) ?_
      exact (SimpleGraph.isNClique_iff _).2 ⟨by simp, by simp⟩
    rcases b with _ | b'
    · exfalso
      refine hGc {v} (by simpa using hv) ?_
      exact (SimpleGraph.isNClique_iff _).2 ⟨by simp, by simp⟩
    set N := s.filter (G.Adj v) with hN
    set M := s.filter (fun w => w ≠ v ∧ ¬ G.Adj v w) with hM
    have hsub : s ⊆ insert v (N ∪ M) := by
      intro w hw
      by_cases hwv : w = v
      · simp [hwv]
      · by_cases ha : G.Adj v w
        · simp [hN, hw, ha]
        · simp [hM, hw, hwv, ha]
    have hNc : N.card < (a' + (b' + 1)).choose a' := by
      refine ih (a' + (b' + 1)) (by omega) a' (b' + 1) rfl N ?_ ?_
      · intro t ht hcl
        have hts : t ⊆ s := fun w hw => (Finset.mem_filter.1 (ht hw)).1
        refine hG (insert v t) ?_ (hcl.insert ?_)
        · exact Finset.insert_subset hv hts
        · intro w hw; exact (Finset.mem_filter.1 (ht hw)).2
      · intro t ht hcl
        exact hGc t (fun w hw => (Finset.mem_filter.1 (ht hw)).1) hcl
    have hMc : M.card < (a' + 1 + b').choose (a' + 1) := by
      refine ih (a' + 1 + b') (by omega) (a' + 1) b' rfl M ?_ ?_
      · intro t ht hcl
        exact hG t (fun w hw => (Finset.mem_filter.1 (ht hw)).1) hcl
      · intro t ht hcl
        have hts : t ⊆ s := fun w hw => (Finset.mem_filter.1 (ht hw)).1
        refine hGc (insert v t) (Finset.insert_subset hv hts) (hcl.insert ?_)
        intro w hw
        have := (Finset.mem_filter.1 (ht hw)).2
        simpa [SimpleGraph.compl_adj, eq_comm] using And.intro (Ne.symm this.1) this.2
    have hcard : s.card ≤ 1 + (N.card + M.card) := by
      calc s.card ≤ (insert v (N ∪ M)).card := Finset.card_le_card hsub
        _ ≤ (N ∪ M).card + 1 := Finset.card_insert_le _ _
        _ ≤ N.card + M.card + 1 := by
          have := Finset.card_union_le N M; omega
        _ = 1 + (N.card + M.card) := by omega
    have e1 : a' + 1 + (b' + 1) = (a' + (b' + 1)) + 1 := by omega
    have e2 : a' + 1 + b' = a' + (b' + 1) := by omega
    rw [e2] at hMc
    rw [e1, Nat.choose_succ_succ]
    have e3 : (a' + (b' + 1)).choose a'.succ = (a' + (b' + 1)).choose (a' + 1) := rfl
    omega

theorem son44_graphs (m : ℕ) :
    Nat.card (SimpleGraph (Fin m)) ≤ 2 ^ m.choose 2 := by
  classical
  let f : SimpleGraph (Fin m) → Finset {a : Sym2 (Fin m) // ¬ a.IsDiag} :=
    fun G => Finset.univ.filter (fun e => e.1 ∈ G.edgeSet)
  have hf : Function.Injective f := by
    intro G H hGH
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have h := congrArg (fun S => (⟨s(x, y), by simpa using hxy⟩ : {a : Sym2 (Fin m) // ¬ a.IsDiag}) ∈ S) hGH
      simpa [f] using h
  have h1 : Nat.card (SimpleGraph (Fin m)) ≤ Nat.card (Finset {a : Sym2 (Fin m) // ¬ a.IsDiag}) :=
    Nat.card_le_card_of_injective f hf
  have h2 : Nat.card (Finset {a : Sym2 (Fin m) // ¬ a.IsDiag}) = 2 ^ m.choose 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Sym2.card_subtype_not_diag, Fintype.card_fin]
  omega

open OMA.S_mo_72411 in
theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  intro i j R
  have h0 : ∀ n ≥ R, count i j n = 0 := by
    intro n hn
    have : {G : SimpleGraph (Fin n) |
        (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
          (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)} = ∅ := by
      ext G
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hG, -, hGc⟩
      have := son44_ramsey G (i + j) i j rfl Finset.univ (fun t _ => hG t) (fun t _ => hGc t)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact absurd hn (by simpa [R] using not_le.2 this)
    unfold count
    rw [this]; simp
  refine ⟨h0, ?_⟩
  rw [tsum_eq_sum (s := Finset.range (R - 1))]
  · refine Finset.sum_le_sum (fun n _ => ?_)
    unfold count
    calc _ ≤ Set.ncard (Set.univ : Set (SimpleGraph (Fin (n + 1)))) :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = Nat.card (SimpleGraph (Fin (n + 1))) := Set.ncard_univ _
      _ ≤ _ := son44_graphs (n + 1)
  · intro n hn
    apply h0
    simp only [Finset.mem_range, not_lt] at hn
    omega
