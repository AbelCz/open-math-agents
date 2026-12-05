import OMAStatements.S_mo_462388
import Mathlib

open TopologicalSpace Filter

lemma son18_nonmetr (p : ℕ) (hp : Nat.Prime p) :
    letI : TopologicalSpace (ZMod p) := ⊥
    ¬ MetrizableSpace ((ℕ → Bool) → ZMod p) := by
  letI : TopologicalSpace (ZMod p) := ⊥
  haveI : DiscreteTopology (ZMod p) := ⟨rfl⟩
  classical
  intro hm
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : FirstCountableTopology ((ℕ → Bool) → ZMod p) := inferInstance
  obtain ⟨b, hb⟩ := (nhds (0 : (ℕ → Bool) → ZMod p)).exists_antitone_basis
  have key : ∀ n, ∃ S : Set (ℕ → Bool), S.Finite ∧
      ∀ g : (ℕ → Bool) → ZMod p, (∀ i ∈ S, g i = 0) → g ∈ b n := by
    intro n
    have h1 : b n ∈ nhds (0 : (ℕ → Bool) → ZMod p) := hb.mem n
    rw [nhds_pi, Filter.mem_pi] at h1
    obtain ⟨I, hI, t, ht, hsub⟩ := h1
    refine ⟨I, hI, fun g hg => hsub (fun i hi => ?_)⟩
    have h2 := ht i
    rw [Pi.zero_apply, nhds_discrete, Filter.mem_pure] at h2
    show g i ∈ t i
    rw [hg i hi]; exact h2
  choose S hSfin hS using key
  have hcount : (⋃ n, S n).Countable := Set.countable_iUnion fun n => (hSfin n).countable
  have hex : ∃ i : ℕ → Bool, i ∉ ⋃ n, S n := by
    by_contra hcon
    push Not at hcon
    have : (Set.univ : Set (ℕ → Bool)).Countable := hcount.mono (fun i _ => hcon i)
    haveI : Countable (ℕ → Bool) := Set.countable_univ_iff.mp this
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := he (fun m => !e m m)
    have h3 := congrFun hn n
    cases h : e n n <;> simp [h] at h3
  obtain ⟨i, hi⟩ := hex
  have hU : {g : (ℕ → Bool) → ZMod p | g i = 0} ∈ nhds (0 : (ℕ → Bool) → ZMod p) := by
    apply IsOpen.mem_nhds
    · have hc : Continuous (fun g : (ℕ → Bool) → ZMod p => g i) := continuous_apply i
      have ho : IsOpen ({0} : Set (ZMod p)) := isOpen_discrete _
      exact hc.isOpen_preimage {0} ho
    · simp
  obtain ⟨n, -, hn⟩ := hb.1.mem_iff.mp hU
  have hg : (fun j => if j = i then (1 : ZMod p) else 0) ∈ b n := by
    apply hS
    intro j hj
    have : j ≠ i := fun h => hi (Set.mem_iUnion.mpr ⟨n, h ▸ hj⟩)
    simp [this]
  have := hn hg
  simp at this

lemma son18_sep (p : ℕ) (hp : Nat.Prime p) :
    letI : TopologicalSpace (ZMod p) := ⊥
    SeparableSpace ((ℕ → Bool) → ZMod p) := by
  letI : TopologicalSpace (ZMod p) := ⊥
  haveI : DiscreteTopology (ZMod p) := ⟨rfl⟩
  haveI : Fact p.Prime := ⟨hp⟩
  classical
  let D : Set ((ℕ → Bool) → ZMod p) :=
    Set.range (fun q : (Σ n : ℕ, (Fin n → Bool) → ZMod p) =>
      fun x : ℕ → Bool => q.2 (fun j : Fin q.1 => x j))
  have hD : D.Countable := Set.countable_range _
  refine ⟨⟨D, hD, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hU ⟨g, hg⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨S, u, hu, hsub⟩ := hU g hg
  have hpair : ∀ q : (ℕ → Bool) × (ℕ → Bool), ∃ m : ℕ, q.1 ≠ q.2 → q.1 m ≠ q.2 m := by
    intro q
    by_cases h : q.1 = q.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨m, hm⟩ := Function.ne_iff.mp h
      exact ⟨m, fun _ => hm⟩
  choose M hM using hpair
  let n : ℕ := (S ×ˢ S).sup (fun q => M q + 1)
  have hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ j : Fin n, x j = y j) → x = y := by
    intro x hx y hy hxy
    by_contra hne
    have hle : M (x, y) + 1 ≤ n :=
      Finset.le_sup (f := fun q => M q + 1) (Finset.mem_product.mpr ⟨hx, hy⟩)
    exact hM (x, y) hne (hxy ⟨M (x, y), by omega⟩)
  let h : (Fin n → Bool) → ZMod p := fun t =>
    if hx : ∃ x, x ∈ S ∧ (fun j : Fin n => x j) = t then g (Classical.choose hx) else 0
  have hh : ∀ x ∈ S, h (fun j : Fin n => x j) = g x := by
    intro x hx
    have hex : ∃ x', x' ∈ S ∧ (fun j : Fin n => x' j) = (fun j : Fin n => x j) := ⟨x, hx, rfl⟩
    simp only [h, dif_pos hex]
    have := Classical.choose_spec hex
    have e := hinj _ this.1 x hx (fun j => congrFun this.2 j)
    rw [e]
  refine ⟨fun x => h (fun j : Fin n => x j), hsub ?_, ⟨⟨n, h⟩, rfl⟩⟩
  intro i hi
  show h (fun j : Fin n => i j) ∈ u i
  rw [hh i hi]
  exact (hu i hi).2

theorem OMA.solution : type_of% @OMA.S_mo_462388.main := by
  intro p hp
  letI : TopologicalSpace (ZMod p) := ⊥
  haveI : DiscreteTopology (ZMod p) := ⟨rfl⟩
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨inferInstance, inferInstance, inferInstance, son18_sep p hp, son18_nonmetr p hp⟩
