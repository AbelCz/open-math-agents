import OMAStatements.S_mo_466282
import Mathlib

open OMA.S_mo_466282

lemma code_inj (f g : ℕ → ℕ) (hf : StrictMono f) (hg : StrictMono g) :
    Function.Injective (code f g) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [code] at h
      have : f i = f j := by omega
      rw [hf.injective this]
    | inr j => simp only [code] at h; omega
  | inr i =>
    cases b with
    | inl j => simp only [code] at h; omega
    | inr j =>
      simp only [code] at h
      have : g i = g j := by omega
      rw [hg.injective this]

theorem OMA.solution : type_of% @OMA.S_mo_466282.main := by
  classical
  intro f g hf hg
  have hinj := code_inj f g hf hg
  haveI : Infinite (Set.range (code f g)) :=
    (Set.infinite_range_of_injective hinj).to_subtype
  let e : ℕ ≃o Set.range (code f g) := Nat.Subtype.orderIsoOfNat (Set.range (code f g))
  let rank : (ℕ ⊕ ℕ) ≃ ℕ := (Equiv.ofInjective (code f g) hinj).trans e.symm.toEquiv
  have key : ∀ a b, rank a < rank b ↔ code f g a < code f g b := by
    intro a b
    change e.symm (Equiv.ofInjective (code f g) hinj a) < e.symm (Equiv.ofInjective (code f g) hinj b) ↔ _
    rw [e.symm.lt_iff_lt]
    rfl
  refine ⟨rank, ?_, ?_, ?_, ?_, key⟩
  · intro i j hij
    change rank (.inl i) < rank (.inl j)
    rw [key]
    have := hf hij
    simp only [code]; omega
  · intro i j hij
    change rank (.inr i) < rank (.inr j)
    rw [key]
    have := hg hij
    simp only [code]; omega
  · intro i j
    rw [key]; simp only [code]; omega
  · intro i j
    rw [key]; simp only [code]; omega
