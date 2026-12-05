import OMAStatements.S_mo_313576
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  refine ⟨?_, fun z hz => ⟨fun y => ?_, ?_⟩⟩
  · constructor
    · intro a b h; simpa using h
    · intro y; exact ⟨y, by simp⟩
  · set p : ℂ[X] := C z * X ^ d + X - C y with hp
    have hdeg : p.natDegree ≤ d := by
      rw [hp]
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      · exact natDegree_X_le.trans (by omega)
      · exact (natDegree_C _).le.trans (by omega)
    have hcoef : p.coeff d = z := by
      rw [hp]
      simp [coeff_X, coeff_C, show (1:ℕ) ≠ d by omega, show d ≠ 0 by omega]
    have hne : p ≠ 0 := fun h => hz (by rw [← hcoef, h]; simp)
    have hsub : {x : ℂ | z * x ^ d + x = y} ⊆ ↑p.roots.toFinset := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
      simp only [hp, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination hx
    calc {x : ℂ | z * x ^ d + x = y}.ncard ≤ (↑p.roots.toFinset : Set ℂ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = p.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := card_roots' p
      _ ≤ d := hdeg
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hm : 0 < m := by omega
    set a : ℂ := -z⁻¹ with ha
    have ha0 : a ≠ 0 := by simp [ha, hz]
    have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
      Complex.isPrimitiveRoot_exp m hm.ne'
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a hm
    have hcard : (Polynomial.nthRoots m a).toFinset.card = m := by
      rw [Multiset.toFinset_card_of_nodup (hprim.nthRoots_nodup ha0), hprim.card_nthRoots,
        if_pos ⟨α, hα⟩]
    have hset : {x : ℂ | z * x ^ (m + 1) + x = 0} =
        insert 0 (↑(Polynomial.nthRoots m a).toFinset : Set ℂ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_nthRoots hm, ha]
      constructor
      · intro h
        by_cases hx : x = 0
        · exact Or.inl hx
        · right
          have : x * (z * x ^ m + 1) = 0 := by rw [← h]; ring
          have h2 : z * x ^ m + 1 = 0 := (mul_eq_zero.1 this).resolve_left hx
          field_simp
          linear_combination h2
      · rintro (rfl | h)
        · simp
        · have : z * x ^ m = -1 := by field_simp at h; linear_combination h
          calc z * x ^ (m + 1) + x = x * (z * x ^ m + 1) := by ring
            _ = 0 := by rw [this]; ring
    rw [hset, Set.ncard_insert_of_notMem, Set.ncard_coe_finset, hcard]
    · simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hm]
      intro h
      rw [zero_pow hm.ne'] at h
      exact ha0 h.symm
