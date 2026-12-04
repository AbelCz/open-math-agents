import OMAStatements.S_arxiv_2012_02751

namespace Fab4S
open Filter Topology OMA.S_arxiv_2012_02751

theorem L {X : Type*} [TopologicalSpace X] [T1Space X] {ι : Type*} [LinearOrder ι] [Nonempty ι]
    (f : ι → X) (B : Set X) (hB : B.Countable) (hf : ∀ i, f i ∈ B) (x : X)
    (hx : Tendsto f atTop (𝓝 x)) :
    x ∈ B ∨ ∃ g : ℕ → X, (∀ n, g n ∈ B) ∧ Tendsto g atTop (𝓝 x) := by
  by_cases hxB : x ∈ B
  · exact Or.inl hxB
  right
  have hne : B.Nonempty := ⟨f (Classical.arbitrary ι), hf _⟩
  obtain ⟨b, hb⟩ := hB.exists_eq_range hne
  have hbn : ∀ n, b n ≠ x := by
    intro n h
    apply hxB
    rw [hb, ← h]
    exact Set.mem_range_self n
  have hev : ∀ n, ∃ a, ∀ i ≥ a, f i ≠ b n := by
    intro n
    have hmem : ({b n}ᶜ : Set X) ∈ 𝓝 x :=
      isOpen_compl_singleton.mem_nhds (fun h => hbn n h.symm)
    have := hx hmem
    exact Filter.eventually_atTop.mp this
  choose I hI using hev
  have hunb : ∀ a : ι, ∃ n, a ≤ I n := by
    intro a
    by_contra hcon
    push_neg at hcon
    have hfa : f a ∈ Set.range b := hb ▸ hf a
    obtain ⟨n, hn⟩ := hfa
    exact hI n a (le_of_lt (hcon n)) hn.symm
  have hnonempty : ∀ n : ℕ, (Finset.range (n + 1)).Nonempty := fun n => ⟨0, by simp⟩
  have hj : Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' (hnonempty n) I) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro a
    obtain ⟨n, hn⟩ := hunb a
    apply Filter.eventually_atTop.mpr
    refine ⟨n, fun k hk => ?_⟩
    exact hn.trans (Finset.le_sup' I (Finset.mem_range.mpr (by omega)))
  exact ⟨fun n => f ((Finset.range (n + 1)).sup' (hnonempty n) I), fun n => hf _, hx.comp hj⟩

theorem thm (X : Type*) [TopologicalSpace X] [T3Space X]
    (hP : Pseudoradial X) (A : Set X) (hA : A.Countable) (z : X) (hz : z ∈ closure A \ A) :
    z ∈ closure (seqClosure A \ A) := by
  by_contra hcon
  have hC : (closure (seqClosure A \ A))ᶜ ∈ 𝓝 z := isClosed_closure.isOpen_compl.mem_nhds hcon
  obtain ⟨K, ⟨hKz, hKc⟩, hKsub⟩ := (closed_nhds_basis z).mem_iff.mp hC
  have hrad : RadiallyClosed (A ∩ K) := by
    intro κ _ _ f x hf hx
    have hxK : x ∈ K := hKc.mem_of_tendsto hx (Filter.Eventually.of_forall (fun i => (hf i).2))
    refine ⟨?_, hxK⟩
    rcases L f (A ∩ K) (hA.mono Set.inter_subset_left) hf x hx with h | ⟨g, hg, hgx⟩
    · exact h.1
    · by_contra hxA
      have hxs : x ∈ seqClosure A \ A := ⟨⟨g, fun n => (hg n).1, hgx⟩, hxA⟩
      exact hKsub hxK (subset_closure hxs)
  have hclosed : IsClosed (A ∩ K) := hP _ hrad
  have hzcl : z ∈ closure (A ∩ K) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    have h2 := mem_closure_iff_nhds.mp hz.1 (t ∩ K) (Filter.inter_mem ht hKz)
    obtain ⟨y, ⟨hyt, hyK⟩, hyA⟩ := h2
    exact ⟨y, hyt, hyA, hyK⟩
  rw [hclosed.closure_eq] at hzcl
  exact hz.2 hzcl.1

end Fab4S

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751.main := by
  intro X _ _ hP A hA z hz
  exact Fab4S.thm X hP A hA z hz
