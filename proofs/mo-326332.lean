import OMAStatements.S_mo_326332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326332.main := by
  intro P _ F k hF hk
  classical
  have : Infinite F := hF.to_subtype
  let U : Ultrafilter F := Ultrafilter.of (Filter.cofinite : Filter F)
  have hU : (U : Filter F) ≤ Filter.cofinite := Ultrafilter.of_le _
  have hcof : ∀ t : Set F, t.Finite → tᶜ ∈ U := fun t ht => hU ht.compl_mem_cofinite
  have hr : ∀ x : F, ∃ p : P, {y : F | x.1 ⊓ y.1 = p} ∈ U := by
    intro x
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, _⟩ := hk x.1 x.2
    have hall : ∀ p ∈ s, {y : F | x.1 ⊓ y.1 = p}ᶜ ∈ U := fun p _ =>
      Ultrafilter.compl_mem_iff_notMem.2 (hcon p)
    have hI : (⋂ p ∈ s, {y : F | x.1 ⊓ y.1 = p}ᶜ) ∈ U := (Filter.biInter_finset_mem s).2 hall
    obtain ⟨y, hy⟩ := Filter.nonempty_of_mem hI
    have hmem : x.1 ⊓ y.1 ∈ s := by
      have : x.1 ⊓ y.1 ∈ Set.Iic x.1 := inf_le_left
      rw [← hs] at this
      exact_mod_cast this
    have := Set.mem_iInter₂.1 hy _ hmem
    exact this rfl
  choose r hr using hr
  have hnext : ∀ l : List F, ∃ z : F, (∀ x ∈ l, x.1 ⊓ z.1 = r x) ∧ z ∉ l := by
    intro l
    have h1 : (⋂ x ∈ l.toFinset, {y : F | x.1 ⊓ y.1 = r x}) ∈ U :=
      (Filter.biInter_finset_mem _).2 (fun x _ => hr x)
    have h2 := hcof (l.toFinset : Set F) l.toFinset.finite_toSet
    obtain ⟨z, hz1, hz2⟩ := Filter.nonempty_of_mem (Filter.inter_mem h1 h2)
    refine ⟨z, fun x hx => ?_, ?_⟩
    · exact Set.mem_iInter₂.1 hz1 x (by simpa using hx)
    · intro hz
      exact hz2 (by simpa using hz)
  choose nx hnx1 hnx2 using hnext
  let L : ℕ → List F := fun n => Nat.rec [] (fun _ l => nx l :: l) n
  let s : ℕ → F := fun n => nx (L n)
  have hL : ∀ n, L (n + 1) = s n :: L n := fun n => rfl
  have hmemL : ∀ i j, i < j → s i ∈ L j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rw [hL]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact List.mem_cons_of_mem _ (ih h)
      · subst h; exact List.mem_cons_self
  have hmeet : ∀ i j, i < j → (s i).1 ⊓ (s j).1 = r (s i) := fun i j hij =>
    hnx1 (L j) (s i) (hmemL i j hij)
  have hinj : Function.Injective s := by
    have hne : ∀ i j, i < j → s i ≠ s j := fun i j hij h => by
      have h1 : s j ∈ L j := h ▸ hmemL i j hij
      exact hnx2 (L j) h1
    intro i j h
    by_contra hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact hne i j h' h
    · exact hne j i h' h.symm
  let ρ : ℕ → P := fun i => r (s i)
  have hρle : ∀ i j, i < j → ρ i ≤ (s j).1 := by
    intro i j hij
    show r (s i) ≤ _
    rw [← hmeet i j hij]
    exact inf_le_right
  have hfin : (Set.range ρ).Finite := by
    by_contra hinf
    have hinf' : (Set.range ρ).Infinite := hinf
    obtain ⟨t, ht, htc⟩ := hinf'.exists_subset_card_eq (k + 1)
    have : ∀ p ∈ t, ∃ i, ρ i = p := fun p hp => ht hp
    choose g hg using this
    let N : ℕ := t.attach.sup (fun p => g p.1 p.2) + 1
    obtain ⟨D, hD, hDc⟩ := hk (s N).1 (s N).2
    have hsub : t ⊆ D := by
      intro p hp
      have h1 : p ≤ (s N).1 := by
        have h3 : g p hp ≤ t.attach.sup (fun p => g p.1 p.2) :=
          Finset.le_sup (f := fun p : t => g p.1 p.2) (Finset.mem_attach _ ⟨p, hp⟩)
        have := hρle (g p hp) N (by omega)
        rwa [hg p hp] at this
      have : p ∈ Set.Iic (s N).1 := h1
      rw [← hD] at this
      exact_mod_cast this
    have := Finset.card_le_card hsub
    omega
  have : Finite (Set.range ρ) := hfin.to_subtype
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (fun i : ℕ => (⟨ρ i, ⟨i, rfl⟩⟩ : Set.range ρ))
  have hA : {i : ℕ | ρ i = y.1}.Infinite := by
    have : Infinite ((fun i : ℕ => (⟨ρ i, ⟨i, rfl⟩⟩ : Set.range ρ)) ⁻¹' {y}) := hy
    have h2 := Set.infinite_coe_iff.1 this
    refine h2.mono ?_
    intro i hi
    have : (⟨ρ i, ⟨i, rfl⟩⟩ : Set.range ρ) = y := hi
    exact congrArg Subtype.val this
  have hinj2 : Function.Injective (fun i => (s i).1) := fun i j h => hinj (Subtype.ext h)
  refine ⟨(fun i => (s i).1) '' {i : ℕ | ρ i = y.1}, ?_, hA.image hinj2.injOn, y.1, ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    exact (s i).2
  · have key : ∀ i j, i < j → ρ i = y.1 → (s i).1 ⊓ (s j).1 = y.1 := by
      intro i j hij hi
      rw [hmeet i j hij]; exact hi
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hi
    · rw [inf_comm]; exact key j i h hj
