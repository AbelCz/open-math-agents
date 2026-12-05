import OMAStatements.S_mo_308706
import Mathlib

open Equiv OMA.S_mo_308706 in
theorem OMA.solution : type_of% @OMA.S_mo_308706.main := by
  have card_cent : ∀ p : Perm (Fin 4), (p = swap 0 2 * swap 1 3 ∨ p = swap 0 3 * swap 1 2) →
      Nat.card (Subgroup.centralizer ({p} : Set (Perm (Fin 4)))) = 8 := by
    intro p hp
    rw [Nat.card_congr (Equiv.subtypeEquivRight (p := fun g => g ∈ Subgroup.centralizer ({p} : Set (Perm (Fin 4)))) (q := fun g => p * g = g * p) (fun g => by simp [Subgroup.mem_centralizer_iff, eq_comm])), Nat.card_eq_fintype_card, Fintype.card_subtype]
    rcases hp with rfl | rfl <;> decide
  have nil_of : ∀ (p x g : Perm (Fin 4)), (p = swap 0 2 * swap 1 3 ∨ p = swap 0 3 * swap 1 2) →
      x ∈ Subgroup.centralizer ({p} : Set (Perm (Fin 4))) →
      g ∈ Subgroup.centralizer ({p} : Set (Perm (Fin 4))) →
      g ∈ nilpotentizer x := by
    intro p x g hp hx hg
    have hP : IsPGroup 2 (Subgroup.centralizer ({p} : Set (Perm (Fin 4)))) :=
      IsPGroup.of_card (n := 3) (by rw [card_cent p hp]; norm_num)
    have hle : Subgroup.closure ({x, g} : Set (Perm (Fin 4))) ≤
        Subgroup.centralizer ({p} : Set (Perm (Fin 4))) := by
      rw [Subgroup.closure_le]
      intro y hy
      rcases hy with rfl | rfl
      · exact hx
      · exact hg
    exact (hP.to_le hle).isNilpotent
  rintro ⟨H, hH⟩
  have hmem : ∀ g, g ∈ H ↔ g ∈ nilpotentizer (swap 0 1 * swap 2 3) := by
    intro g
    rw [← SetLike.mem_coe, hH]
  have hx : ∀ p, (p = swap 0 2 * swap 1 3 ∨ p = swap 0 3 * swap 1 2) →
      (swap 0 1 * swap 2 3) ∈ Subgroup.centralizer ({p} : Set (Perm (Fin 4))) := by
    intro p hp
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    rcases hp with rfl | rfl <;> decide
  have h1 : swap 0 2 ∈ H := by
    rw [hmem]
    refine nil_of (swap 0 2 * swap 1 3) _ _ (Or.inl rfl) (hx _ (Or.inl rfl)) ?_
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    decide
  have h2 : swap 0 3 ∈ H := by
    rw [hmem]
    refine nil_of (swap 0 3 * swap 1 2) _ _ (Or.inr rfl) (hx _ (Or.inr rfl)) ?_
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    decide
  have h3 := (hmem _).1 (H.mul_mem h1 h2)
  have hnil : Group.IsNilpotent (Subgroup.closure
      ({swap 0 1 * swap 2 3, swap 0 2 * swap 0 3} : Set (Perm (Fin 4)))) := h3
  set K := Subgroup.closure ({swap 0 1 * swap 2 3, swap 0 2 * swap 0 3} : Set (Perm (Fin 4)))
    with hK
  have hxK : (swap 0 1 * swap 2 3) ∈ K := Subgroup.subset_closure (by simp)
  have hcK : (swap 0 2 * swap 0 3) ∈ K := Subgroup.subset_closure (by simp)
  have hx1 : (swap 0 1 * swap 2 3 : Perm (Fin 4)) ≠ 1 := by decide
  haveI : Nontrivial K := ⟨⟨⟨_, hxK⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
  haveI := hnil
  obtain ⟨z, hz⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1
    (Group.IsNilpotent.center_ne_bot (G := K))
  have c1 := Subgroup.mem_center_iff.1 z.2 ⟨_, hxK⟩
  have c2 := Subgroup.mem_center_iff.1 z.2 ⟨_, hcK⟩
  have c1' := congrArg Subtype.val c1
  have c2' := congrArg Subtype.val c2
  simp only [Subgroup.coe_mul] at c1' c2'
  have key : ∀ w : Perm (Fin 4), (swap 0 1 * swap 2 3) * w = w * (swap 0 1 * swap 2 3) →
      (swap 0 2 * swap 0 3) * w = w * (swap 0 2 * swap 0 3) → w = 1 := by decide
  apply hz
  apply Subtype.ext; apply Subtype.ext
  exact key _ c1' c2'
