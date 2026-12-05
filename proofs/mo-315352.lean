import OMAStatements.S_mo_315352

-- Problem: Generating Subsets of a Multiset in Ascending Order of the Sums of the Elements of the Subset
-- Upstream: formal-conjectures statements/mo-315352.lean:0 (declaration OMA.S_mo_315352.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_315352 in
theorem bySum_aux : ∀ xs : List ℤ,
    (bySum xs).Perm (xs.sublists.map fun l => (l.sum, l)) ∧
    (bySum xs).Pairwise (fun u v => u.1 ≤ v.1) := by
  intro xs
  induction xs with
  | nil => simp [bySum]
  | cons a xs ih =>
    obtain ⟨hp, hs⟩ := ih
    have hmap : List.Perm (xs.sublists.map fun l => (l.sum, l)) (xs.sublists.map fun l => (l.sum, l)) := List.Perm.refl _
    have h2 : ((bySum xs).map fun (p : ℤ × List ℤ) => (a + p.1, a :: p.2)).Pairwise (fun u v => u.1 ≤ v.1) := by
      rw [List.pairwise_map]
      exact hs.imp (fun {x y} h => by simpa using h)
    constructor
    · simp only [bySum]
      refine List.Perm.trans (List.merge_perm_append _) ?_
      refine List.Perm.trans (List.Perm.append hp (hp.map _)) ?_
      refine List.Perm.trans ?_ ((List.sublists_cons_perm_append a xs).map _).symm
      simp only [List.map_append, List.map_map]
      refine List.Perm.append_left _ (List.Perm.of_eq ?_)
      refine List.map_congr_left fun l _ => ?_
      simp
    · simp only [bySum]
      refine List.Pairwise.imp (R := fun (u v : ℤ × List ℤ) => decide (u.1 ≤ v.1) = true) (fun {x y} h => by simpa using h) ?_
      refine List.pairwise_merge (le := fun (u v : ℤ × List ℤ) => decide (u.1 ≤ v.1)) ?_ ?_ _ _ ?_ ?_
      · intro a b c h1 h2; simp at *; omega
      · intro a b; simp; omega
      · simpa using hs
      · simpa using h2

theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro xs
  obtain ⟨hp, hs⟩ := bySum_aux xs
  have hq : (OMA.S_mo_315352.selections xs).Perm (xs.sublists.filter (· ≠ [])) := by
    unfold OMA.S_mo_315352.selections
    have := (hp.map Prod.snd).filter (fun l => decide (l ≠ []))
    simpa [List.map_map, Function.comp_def] using this
  refine ⟨hq, ?_⟩
  unfold OMA.S_mo_315352.selections
  have hsum : ∀ p ∈ OMA.S_mo_315352.bySum xs, p.1 = p.2.sum := by
    intro p hpm
    have := hp.mem_iff.1 hpm
    simp only [List.mem_map] at this
    obtain ⟨l, _, rfl⟩ := this
    rfl
  have h3 : ((OMA.S_mo_315352.bySum xs).map Prod.snd).Pairwise (fun a b => a.sum ≤ b.sum) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {x y} hx hy h => ?_) hs
    rw [← hsum x hx, ← hsum y hy]; exact h
  exact h3.filter _
