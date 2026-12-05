import OMAStatements.S_mo_299088
import Mathlib

open scoped commutatorElement

open OMA.S_mo_299088 in
theorem OMA.solution : type_of% @OMA.S_mo_299088.main := by
  intro G _
  constructor
  · intro hall a b c d
    classical
    have hm := hall (Subgroup.closure (({a, b, c, d} : Finset G) : Set G))
      ⟨{a, b, c, d}, Finset.card_le_four, rfl⟩
    have mem : ∀ x ∈ ({a, b, c, d} : Finset G), x ∈ Subgroup.closure (({a, b, c, d} : Finset G) : Set G) :=
      fun x hx => Subgroup.subset_closure (by simpa using hx)
    have := congrArg Subtype.val (hm ⟨a, mem a (by simp)⟩ ⟨b, mem b (by simp)⟩ ⟨c, mem c (by simp)⟩ ⟨d, mem d (by simp)⟩)
    simpa [commutatorElement_def] using this
  · intro hG H _ a b c d
    apply Subtype.ext
    simpa [commutatorElement_def] using hG a b c d
