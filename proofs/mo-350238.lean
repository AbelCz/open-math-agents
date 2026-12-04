import OMAStatements.S_mo_350238
import Mathlib

open Equiv

theorem OMA.negFix (m : ℕ) (hm : Even m) (x : ZMod (m + 1)) (h : -x = x) : x = 0 := by
  have h2 : ((2 : ℕ) : ZMod (m + 1)) * x = 0 := by
    have : x + x = 0 := by
      nth_rewrite 1 [← h]
      exact neg_add_cancel x
    push_cast
    rw [two_mul]
    exact this
  have hu : IsUnit ((2 : ℕ) : ZMod (m + 1)) := by
    rw [ZMod.isUnit_iff_coprime]
    rw [Nat.coprime_two_left]
    exact Even.add_one hm
  exact (hu.mul_right_eq_zero).mp h2

theorem OMA.signRot (m : ℕ) :
    Perm.sign (Equiv.addRight (1 : ZMod (m + 1))) = (-1) ^ m := by
  show @Perm.sign (Fin (m + 1)) _ _ (Equiv.addRight (1 : Fin (m + 1))) = (-1) ^ m
  have e : (Equiv.addRight (1 : Fin (m + 1)) : Perm (Fin (m + 1))) = finRotate (m + 1) :=
    Equiv.ext fun i => (finRotate_succ_apply i).symm
  rw [e, sign_finRotate, Nat.add_sub_cancel]

theorem OMA.signNeg (m : ℕ) (hm : Even m) (h2 : 2 ≤ m) :
    ∃ c : ℕ, m = 2 * (c + 1) ∧ Perm.sign (Equiv.neg (ZMod (m + 1))) = (-1) ^ (3 * (c + 1)) := by
  have hsub : ¬ Subsingleton (ZMod (m + 1)) := by
    intro hs
    have := Fintype.card_le_one_iff_subsingleton.mpr hs
    rw [ZMod.card] at this
    omega
  have hne : (Equiv.neg (ZMod (m + 1)) : Perm (ZMod (m + 1))) ≠ 1 := by
    intro h
    have h1 : -(1 : ZMod (m + 1)) = 1 := by
      have := congrArg (fun f : Perm (ZMod (m + 1)) => f 1) h
      simpa using this
    have h0 := OMA.negFix m hm 1 h1
    exact hsub (subsingleton_of_zero_eq_one h0.symm)
  have hsq : (Equiv.neg (ZMod (m + 1)) : Perm (ZMod (m + 1))) ^ 2 = 1 := by
    ext x
    simp [pow_two]
  have hord : orderOf (Equiv.neg (ZMod (m + 1)) : Perm (ZMod (m + 1))) = 2 :=
    orderOf_eq_prime hsq hne
  obtain ⟨c, hc⟩ := Perm.cycleType_prime_order
    (σ := (Equiv.neg (ZMod (m + 1)) : Perm (ZMod (m + 1)))) (by rw [hord]; exact Nat.prime_two)
  rw [hord] at hc
  have hsupp : (Equiv.neg (ZMod (m + 1)) : Perm (ZMod (m + 1))).support
      = Finset.univ.erase 0 := by
    ext x
    simp only [Perm.mem_support, Equiv.neg_apply, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h h0
      apply h
      rw [h0, neg_zero]
    · intro h h0
      exact h (OMA.negFix m hm x h0)
  have hsum := Perm.sum_cycleType (Equiv.neg (ZMod (m + 1)) : Perm (ZMod (m + 1)))
  rw [hc, hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    Multiset.sum_replicate, smul_eq_mul] at hsum
  refine ⟨c, by omega, ?_⟩
  rw [Perm.sign_of_cycleType, hc, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul]
  congr 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  simp only [SetLike.mem_coe, Perm.mem_alternatingGroup]
  rw [OMA.signRot m, neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)]
  by_cases hm : Even m
  · obtain ⟨c, hc, hs⟩ := OMA.signNeg m hm (by omega)
    rw [hs, neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)]
    simp only [Nat.even_iff] at hm ⊢
    constructor
    · rintro ⟨-, h⟩
      omega
    · intro h
      exact ⟨hm, by omega⟩
  · simp only [Nat.even_iff] at hm ⊢
    constructor
    · rintro ⟨h, -⟩
      exact absurd h hm
    · intro h
      omega
