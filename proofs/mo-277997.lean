import OMAStatements.S_mo_277997

open OMA.S_mo_277997 in
theorem part1 {S : Type*} (a : S → ℕ) (n : ℕ) [Finite (Tuples a n)] :
    Nat.card (IsoTypes a n) =
        (∑ σ : Equiv.Perm (Fin n), Nat.card (Fixed a n σ)) / n.factorial := by
  haveI : Finite (Structures a n) := inferInstance
  haveI : Fintype (Structures a n) := Fintype.ofFinite _
  haveI : Fintype (IsoTypes a n) := Fintype.ofFinite _
  classical
  have hfix : ∀ σ : Equiv.Perm (Fin n),
      Nat.card (Fixed a n σ) = Nat.card (MulAction.fixedBy (Structures a n) σ) := by
    intro σ
    refine Nat.card_congr (Equiv.subtypeEquivRight fun R => ?_)
    constructor
    · intro h
      funext t
      exact h t
    · intro h t
      exact congrFun h t
  have key := Nat.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup (Equiv.Perm (Fin n))
    (Structures a n))
  rw [Nat.card_sigma, Nat.card_prod, Nat.card_perm, Nat.card_fin] at key
  simp only [hfix]
  rw [key]
  exact (Nat.mul_div_cancel _ (Nat.factorial_pos n)).symm

open OMA.S_mo_277997 in
open scoped Cardinal in
theorem part2 {S : Type*} (a : S → ℕ) (n : ℕ) [Infinite (Tuples a n)] :
    #(IsoTypes a n) = 2 ^ #(Tuples a n) := by
  classical
  have hSt : #(Structures a n) = 2 ^ #(Tuples a n) := by
    simp [Structures, Cardinal.mk_arrow]
  apply le_antisymm
  · rw [← hSt]
    exact Cardinal.mk_le_of_surjective (Quotient.mk_surjective)
  · rw [← hSt]
    have hex : ∀ R : Structures a n, ∃ g : Equiv.Perm (Fin n),
        g • R = (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (Structures a n)) R).out :=
      fun R => by
        have := Quotient.mk_out (s := MulAction.orbitRel (Equiv.Perm (Fin n)) (Structures a n)) R
        exact this
    let gf : Structures a n → Equiv.Perm (Fin n) := fun R => Classical.choose (hex R)
    have hgf : ∀ R, gf R • R = (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n))
        (Structures a n)) R).out := fun R => Classical.choose_spec (hex R)
    let e : Equiv.Perm (Fin n) ≃ Fin (Nat.factorial n) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin]))
    let F : Structures a n → IsoTypes a n × ULift.{_} (Fin (Nat.factorial n)) :=
      fun R => (Quotient.mk _ R, ULift.up (e (gf R)))
    have hF : Function.Injective F := by
      intro R R' h
      simp only [F, Prod.mk.injEq, ULift.up.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have h3 : gf R = gf R' := e.injective h2
      have h4 := hgf R
      have h5 := hgf R'
      rw [h1, ← h5, h3] at h4
      exact (MulAction.injective (gf R') h4)
    have := Cardinal.mk_le_of_injective hF
    rw [Cardinal.mk_prod] at this
    have hG : #(ULift.{_} (Fin (Nat.factorial n))) = ((Nat.factorial n : ℕ) : Cardinal) := by simp
    rw [hG] at this
    simp only [Cardinal.lift_id] at this
    have hT : Cardinal.aleph0 ≤ #(Tuples a n) := Cardinal.infinite_iff.mp inferInstance
    have hbig : Cardinal.aleph0 ≤ 2 ^ #(Tuples a n) :=
      hT.trans (Cardinal.cantor _).le
    rw [← hSt] at hbig
    have hΩ : Cardinal.aleph0 ≤ #(IsoTypes a n) := by
      by_contra hlt
      push Not at hlt
      have h2 : #(IsoTypes a n) * ((Nat.factorial n : ℕ) : Cardinal) < Cardinal.aleph0 :=
        Cardinal.mul_lt_aleph0 hlt (Cardinal.natCast_lt_aleph0)
      exact absurd (hbig.trans this) (not_le.mpr h2)
    rw [Cardinal.mul_eq_left hΩ ((Cardinal.natCast_lt_aleph0).le.trans hΩ)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at this
    exact this

theorem OMA.solution : type_of% @OMA.S_mo_277997.main := by
  intro S a n
  exact ⟨fun {h} => part1 a n, fun {h} => part2 a n⟩
