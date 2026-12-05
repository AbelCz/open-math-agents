import OMAStatements.S_mo_123067
import Mathlib

open Set

def Son18CU {X : Type*} [Bornology X] (s : Set X) : Prop :=
  ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ s = ⋃ i, u i

lemma son18_cu_iUnion {X : Type*} [Bornology X] (f : ℕ → Set X) (h : ∀ n, Son18CU (f n)) :
    Son18CU (⋃ n, f n) := by
  choose u hb he using h
  refine ⟨fun k => u (Nat.unpair k).1 (Nat.unpair k).2, fun k => hb _ _, ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    rw [he n] at hn
    obtain ⟨i, hi⟩ := mem_iUnion.mp hn
    exact ⟨Nat.pair n i, by simpa using hi⟩
  · rintro ⟨k, hk⟩
    refine ⟨(Nat.unpair k).1, ?_⟩
    rw [he]
    exact mem_iUnion.mpr ⟨_, hk⟩

lemma son18_cu_inter {X : Type*} [Bornology X] (s t : Set X) (h : Son18CU s) : Son18CU (s ∩ t) := by
  obtain ⟨u, hb, he⟩ := h
  refine ⟨fun i => u i ∩ t, fun i => (hb i).subset inter_subset_left, ?_⟩
  rw [he, iUnion_inter]

theorem OMA.solution : type_of% @OMA.S_mo_123067.main := by
  intro X _ s
  let ms : MeasurableSpace X :=
    { MeasurableSet' := fun s => Son18CU s ∨ Son18CU sᶜ
      measurableSet_empty := Or.inl ⟨fun _ => ∅, fun _ => Bornology.isBounded_empty, by simp⟩
      measurableSet_compl := by
        intro s hs
        rcases hs with h | h
        · exact Or.inr (by simpa using h)
        · exact Or.inl h
      measurableSet_iUnion := by
        intro f hf
        by_cases hall : ∀ n, Son18CU (f n)
        · exact Or.inl (son18_cu_iUnion f hall)
        · push Not at hall
          obtain ⟨n, hn⟩ := hall
          have hc : Son18CU (f n)ᶜ := (hf n).resolve_left hn
          refine Or.inr ?_
          have : (⋃ i, f i)ᶜ = (f n)ᶜ ∩ (⋃ i, f i)ᶜ := by
            ext x
            simp only [mem_compl_iff, mem_iUnion, mem_inter_iff, not_exists]
            constructor
            · intro h; exact ⟨h n, h⟩
            · intro h; exact h.2
          rw [this]
          exact son18_cu_inter _ _ hc }
  have hgen : MeasurableSpace.generateFrom {t : Set X | Bornology.IsBounded t} ≤ ms := by
    apply MeasurableSpace.generateFrom_le
    intro t ht
    exact Or.inl ⟨fun _ => t, fun _ => ht, (iUnion_const t).symm⟩
  constructor
  · intro h
    exact hgen s h
  · intro h
    have hm : ∀ t : Set X, Son18CU t →
        @MeasurableSet X (MeasurableSpace.generateFrom {t : Set X | Bornology.IsBounded t}) t := by
      rintro t ⟨u, hb, rfl⟩
      exact MeasurableSet.iUnion fun i => MeasurableSpace.measurableSet_generateFrom (hb i)
    rcases h with ⟨u, hb, hs⟩ | ⟨u, hb, hs⟩
    · exact hm s ⟨u, hb, hs⟩
    · have := hm sᶜ ⟨u, hb, hs⟩
      simpa using this.compl
