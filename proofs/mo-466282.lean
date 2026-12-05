import OMAStatements.S_mo_466282

open OMA.S_mo_466282

theorem OMA.solution : type_of% @OMA.S_mo_466282.main := by
  classical
  intro f g hf hg
  have inj : Function.Injective (code f g) := by
    intro a b h
    rcases a with i | i <;> rcases b with j | j <;> simp only [code] at h
    · have := hf.injective (by omega : f i = f j); rw [this]
    · omega
    · omega
    · have := hg.injective (by omega : g i = g j); rw [this]
  haveI : Infinite (Set.range (code f g)) := (Set.infinite_range_of_injective inj).to_subtype
  let e : (ℕ ⊕ ℕ) ≃ Set.range (code f g) := Equiv.ofInjective (code f g) inj
  let o := Nat.Subtype.orderIsoOfNat (Set.range (code f g))
  let rank : (ℕ ⊕ ℕ) ≃ ℕ := e.trans o.symm.toEquiv
  have key : ∀ a b, rank a < rank b ↔ code f g a < code f g b := by
    intro a b
    show o.symm (e a) < o.symm (e b) ↔ _
    rw [o.symm.lt_iff_lt]
    rfl
  refine ⟨rank, ?_, ?_, ?_, ?_, key⟩
  · intro i j hij
    rw [key]; simp only [code]; have := hf hij; omega
  · intro i j hij
    rw [key]; simp only [code]; have := hg hij; omega
  · intro i j
    rw [key]; simp only [code]; omega
  · intro i j
    rw [key]; simp only [code]; omega
